import RangeKeys.Proof.HashedPlan
import RangeKeys.Proof.ListsCount
/-! # The counts of the forger for names that show their corrupt places -/
noncomputable section
namespace RangeKeys.Hashed
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {α : Type}

/-- A layer that answers a call by at most one call below adds its own calls to those of the adversary. -/
theorem calls_layer {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
    (h : ∀ x s, o x → ∃ f, L.host x s = (·, s) <$> f ∧ Law.Calls (onBelow o') f 1) {A : I → Prog Q R α} {n k : ℕ}
    (u : L.Own o (onBelow o') A n) (hk : ∀ i, Law.Calls o (A i) k) (i : I') : Law.Calls o' (L.run A i) (k + n) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n k, L.Mine o (onBelow o') p s n → Law.Calls o p k →
      Law.Calls (onBelow o') ((p.serve L.host s).bind fun r => L.last r.1 r.2) (k + n) := by
    induction p with
    | ret b => exact fun _ _ _ u _ => Law.calls_mono u (Nat.le_add_left ..)
    | draw p f ih => exact fun s n k u c b hb => ih b s n k (u b hb) (c b hb)
    | ask x f ih =>
      intro s n k u c
      unfold Layer.Mine at u
      rw [show (Prog.ask x f).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      split_ifs at u with hx
      · obtain ⟨g, e, w⟩ := h x s hx
        have c1 : 1 ≤ k := by simpa [hx] using c.1
        rw [e, Law.spends_map]
        exact Law.spends_of_calls w (by omega) fun r m l =>
          Law.calls_mono (ih r s n (k - 1) (u r) (by simpa [hx] using c.2 r)) (by omega)
      · exact Pass.spends_up u (Nat.le_add_left ..) fun r m m' e l =>
          Law.calls_mono (ih _ _ _ k e (by simpa [hx] using c.2 r.1)) (by omega)
  rw [Layer.run, aside, Common.serve_keeps, Law.calls_map, Law.calls_iff]
  exact Common.spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2 (Pass.spends_up (u i) (Nat.le_add_left ..) fun y m m' e l =>
    Law.calls_mono (all _ _ _ k e (hk _)) (by omega)))) _

variable (c : Cut G) (F : Pads c)
def wrap (B : Book G) (X : Full.Dealing G) : Layer ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move.Reply (B := B) (X := X)) (Forgery B)
    ((Rho × Mat) × (Fin (shown c F B).n → (bare G).Γ.PK)) (Lists.Move.Reply (Y := shown c F B) (X := bareDealing X))
    (Lists.Forgery (shown c F B)) where
  σ := (Fin B.n → G.Γ.SK) × Front B
  Z := Own B
  V := Own.Ans c
  ν := Own.law c
  first i := (fun k => ((i.1, fun j => (k j).1), (fun j => (k j).2), ⟨fun _ => none, []⟩)) <$> each B.n fun _ => lowH c F G.Γ.keygen
  host x u := (fun r => (r.1, u.1, r.2)) <$> plays c F u.1 x u.2
  last f u := pure ⟨B.mark (u.2.target f) f.L.bad, f.pk, f.who, fun _ => (), f.msg, f.sigs⟩
theorem toNamed_eq (𝒜 : Adversary B X) : toNamed c F 𝒜 = (wrap c F B X).run 𝒜 := by
  funext i
  refine congrArg (aside _) (Eq.trans (congrArg (Prog.bind _) (funext fun k => ?_)) (Law.map_bind ..).symm)
  have e := serve_abs (fun u : Front B => ((fun j => (k j).2), u)) (h := plays c F fun j => (k j).2)
    (h' := (wrap c F B X).host) (fun _ _ => rfl) (𝒜 (i.1, fun j => (k j).1)) ⟨fun _ => none, []⟩
  refine Eq.trans ?_ (congrArg (Prog.bind · fun r => (wrap c F B X).last r.1 r.2) e)
  refine Eq.trans ?_ (Law.map_bind _ _ _).symm
  rfl
theorem wrap_profile : (wrap c F B X).Profile Move.isHash Lists.Move.isHash (max · 1) := fun x u hx => by
  cases x with
  | hash y => exact ⟨send c F (.hash y), rfl, fun k => weigh_below rfl (le_max_left ..)⟩
  | commit e op => exact ⟨send c F (.commit e op), rfl, fun k => weigh_below rfl (le_max_left ..)⟩
  | draw e σ => exact ⟨send c F (.draw e σ), rfl, fun k => weigh_below rfl (le_max_left ..)⟩
  | name y => exact ⟨answer c F y, rfl, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩
  | _ => cases hx
/-- Calls of hashes below (`b`), or messages. -/
abbrev mark (b : Bool) : Lists.Move (shown c F B) (bareDealing X) ⊕ Own B → Bool := onBelow fun y => Lists.Move.isHash y == b
theorem answer_calls (b) (x : Name B) : (answer (X := X) c F x).Calls (mark c F b) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem lowH_calls (b) {p : P α} {w : ℕ} (h : p.Calls (fun _ => true) w) : (lowH (B := B) (X := X) c F p).Calls (mark c F b) (b.toNat * w) :=
  .via (fun _ => by cases b <;> exact ⟨le_rfl, fun _ => trivial⟩) h
variable {E : Fin G.f ↪ Party G} {w : ℕ}
theorem wrap_own (b : Bool) (h : B.Fit E w) {𝒜 : Adversary B X} {n : ℕ} (hA : Sends Move.isHash 𝒜 n) :
    (wrap c F B X).Own Move.isHash (mark c F b) 𝒜 (((!b).toNat + b.toNat * ((B.n + 1) * w)) * (n + 2)) := by
  have spend {β : Type} {p : Lower c F B X β} {k : ℕ} (hp : p.Calls (mark c F b) k) : Law.Spends (mark c F b) p k fun _ _ => True :=
    spends_of hp.law (RangeKeys.leaves_true p)
  have msg (y : Lists.Move (shown c F B) (bareDealing X)) (hy : y.isHash = false) : (send c F y).Calls (mark c F b) (!b).toNat :=
    ⟨by cases b <;> simp [mark, onBelow, hy], fun _ => trivial⟩
  have le : b.toNat * w ≤ b.toNat * ((B.n + 1) * w) := Nat.mul_le_mul_left _ (by nlinarith)
  have sg (sk : Fin B.n → G.Γ.SK) (u j x pk terms o) : (signs (fun y => answer (X := X) c F (.list y))
      (fun j m => lowH c F (G.Γ.sign (sk j) m)) u j x pk terms o).Calls (mark c F b) (b.toNat * ((B.n + 1) * w)) :=
    .bind_le (answer_calls c F b _) (fun _ => .map (lowH_calls c F b (h.base.calls.2.1 _ _))) (by omega)
  refine (Hop.owns _ _ _ _ _ _ _ _ (wrap c F B X) _ _ 𝒜 n hA).1 (fun _ => True) _ ⟨fun i => spend ?_, fun x u hx _ => spend (.map ?_),
    fun _ _ _ => trivial⟩
  · exact .map ((Prog.Calls.each fun _ => lowH_calls c F b h.base.calls.1).mono
      (by nlinarith [Nat.zero_le (!b).toNat, Nat.zero_le (b.toNat * w)]))
  · cases x with
    | hash | commit | draw | name => exact absurd rfl hx
    | «open» x => exact .bind_le (answer_calls c F b _) (fun _ => .bind (answer_calls c F b _) fun _ => .ite (.map (msg _ rfl)) (.pure _ _)) (by omega)
    | turn κ S t => exact .map ((msg _ rfl).mono (Nat.le_add_right ..))
    | vouch κ i pk =>
      simp only [plays]; split
      · exact .bind (msg _ rfl) fun _ => .ite (sg ..) (.pure _ _)
      · exact .pure _ _
    | other j x pk terms => exact .ite ((sg ..).mono (Nat.le_add_left ..)) (.pure _ _)
    | sign j m => exact .ite (.map ((lowH_calls c F b (h.base.calls.2.1 _ _)).mono (by omega))) (.pure _ _)
theorem counts : Counts := by
  intro G B X c F E w h 𝒜 n m hA
  have o1 : (wrap c F B X).Own Move.isHash (onBelow Lists.Move.isHash) 𝒜 (B.added w n) := by
    have := wrap_own c F true h hA.1
    simp only [mark, Bool.not_true, Bool.toNat_false, Bool.toNat_true, one_mul, zero_add, beq_true] at this
    exact this
  have o2 : (wrap c F B X).Own Move.isHash (onBelow (!Lists.Move.isHash ·)) 𝒜 (n + 2) := by
    have := wrap_own c F false h hA.1
    simp only [mark, Bool.not_false, Bool.toNat_false, Bool.toNat_true, one_mul, zero_mul, add_zero, beq_false] at this
    exact this
  obtain ⟨k⟩ := nonempty_of_prog G.Γ.keygen
  refine ⟨⟨toNamed_eq c F 𝒜 ▸ (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (wrap_profile c F)).2.1 𝒜 _ o2, fun i => ?_⟩, fun v hv =>
    toNamed_eq c F 𝒜 ▸ rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (wrap_profile c F) ⟨fun _ => k.2, fun _ => none, []⟩ 𝒜 v _ o1 hv,
    fun k hk => toNamed_eq c F 𝒜 ▸ calls_layer (fun x u hx => ?_) o1 hk⟩
  · exact RangeKeys.leaves_bind (leaves_serve (P := (·.sigs.length ≤ m)) (leaves_any _ fun _ => RangeKeys.leaves_bind
      (leaves_serve (hA.2 _) _ _) fun _ h => by exact h) _ _) fun _ h => by exact h
  · cases x with
    | hash y => exact ⟨send c F (.hash y), rfl, calls_one _⟩
    | commit e op => exact ⟨send c F (.commit e op), rfl, calls_one _⟩
    | draw e σ => exact ⟨send c F (.draw e σ), rfl, calls_one _⟩
    | name y => exact ⟨answer c F y, rfl, Nat.zero_le _, fun _ => trivial⟩
    | _ => cases hx
end RangeKeys.Hashed
