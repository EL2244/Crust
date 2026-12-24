import RimeEarned.Keygen.Statement
import RimeEarned.Proof.Game
import RimeCapped.Keygen.Join.Wins
/-! # The counts under each identifier at each party -/
noncomputable section
namespace RimeEarned.Keys
open Classical Finset Function Common RimeCapped RimeCapped.Keygen RimeCapped.Counts
theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (r : (x : Q) → Prog Q' R' (R x)) {p : Prog Q R α} (h : Leaves P p) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact leaves_bind (leaves_all (fun v => ih v (h v)) _)
variable {ρ : Row} {pr : Price} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ}
def Sound (s : Keygen.State (form pr S W D)) : Prop := ∀ k, Fixed.Inv pr (s.records k).1 (s.records k).2
theorem record_step (x : Call (form pr S W D)) (s) (t : Sound s) : Leaves (fun r => Sound r.2 ∧ ∀ k,
    Rise (isOpen x) ρ.K (s.records k).1.books.att (r.2.records k).1.books.att ∧ Rise (isCopy x) 1 (s.records k).2.copies (r.2.records k).2.copies)
      (Keygen.answer x s) := by
  have same (s' : Keygen.State (form pr S W D)) (e : s'.records = s.records) : Sound s' ∧ ∀ k,
      Rise (isOpen x) ρ.K (s.records k).1.books.att (s'.records k).1.books.att ∧ Rise (isCopy x) 1 (s.records k).2.copies (s'.records k).2.copies :=
    ⟨fun j => e ▸ t j, fun _ => ⟨.inl (by rw [e]), .inl (by rw [e])⟩⟩
  cases x with
  | ora z => exact leaves_map (leaves_all (fun _ => same _ rfl) _)
  | name p => exact same _ (by dsimp only; split_ifs <;> rfl)
  | start i =>
    rw [Keygen.answer]; split
    · split_ifs
      · exact leaves_map (leaves_all (fun _ => same _ rfl) _)
      · exact same _ rfl
    · exact same _ rfl
  | step m r =>
    rw [Keygen.answer]; split
    · refine leaves_bind (leaves_all (fun _ => leaves_map (leaves_all (fun _ => ?_) _)) _); exact same _ rfl
    · exact same _ rfl
  | recover i r =>
    rw [Keygen.answer]; split
    · split_ifs
      · refine leaves_bind (leaves_all (fun _ => leaves_map (leaves_all (fun _ => ?_) _)) _); exact same _ rfl
      · exact same _ rfl
    · exact same _ rfl
  | away i y =>
    rw [Keygen.answer]; split_ifs
    · exact leaves_map (leaves_all (fun _ => same _ rfl) _)
    · exact same _ rfl
  | request n m =>
    rw [Keygen.answer]; split
    · rename_i g a _
      refine leaves_map (leaves_via _ (leaves_via _ (leaves_mono (Fixed.keep m (_, _) (t (g.gid, a.i))) fun r h => ⟨fun j => ?_, fun j => ?_⟩)))
      · by_cases e : j = (g.gid, a.i)
        · subst e; simpa using h.1
        · simpa [update_of_ne e] using t j
      · by_cases e : j = (g.gid, a.i)
        · subst e; simpa [isOpen, isCopy] using h.2
        · exact ⟨.inl (by simp [update_of_ne e]), .inl (by simp [update_of_ne e])⟩
    · exact same _ rfl
theorem counts : Counts := fun _ _ _ _ _ B s hs =>
  leaves_mono (leaves_serve (I := Sound) (fun x s t => leaves_mono (record_step x s t) fun _ h => h.1) B fun j => by rw [hs]; exact Fixed.inv_start)
    fun _ t k => Tally.counts (t k) ()
theorem rationed : Rationed := fun _ _ _ _ _ _ s _ _ hs ho hc _ g t r hr k =>
  have start : Sound s := fun j => by rw [hs]; exact Fixed.inv_start
  ⟨rises (I := Sound) (μ := fun s => (s.records k).1.books.att) (fun x s t => leaves_mono (record_step x s t) fun _ h => ⟨h.1, (h.2 k).1⟩) ho start
    (by rw [hs]; rfl) g t r hr, (rises (I := Sound) (μ := fun s => (s.records k).2.copies)
      (fun x s t => leaves_mono (record_step x s t) fun _ h => ⟨h.1, (h.2 k).2⟩) hc start (by rw [hs]; rfl) g t r hr).trans_eq (Nat.one_mul _)⟩
theorem seen {G : Setting} {T : Signer G} (f : Keygen.Forgery G) (s : Keygen.State T) :
    Leaves (fun o => ∀ y ∈ o, ∃ gid, y.1 = under s.records gid) (outcome f s) := by
  unfold outcome
  cases s.description with
  | none => intro y hy; cases hy
  | some p =>
    refine leaves_bind (leaves_all (fun o => ?_) _)
    cases o with
    | none => intro y hy; cases hy
    | some g =>
      refine leaves_map (leaves_all (fun a y hy => ?_) _)
      split_ifs at hy
      · cases a with
        | none => cases hy
        | some a => cases hy; exact ⟨_, rfl⟩
      · cases hy
open Common.Hop in
theorem plain : Plain := by
  intro ρ pr cp S W D w i A o ho hc hK
  have law (c : Keygen.Win (form pr S W D)) : (game _ c).chance A = (avg (lazy Ora.law (Hop.play (Hop.raise ((game (form pr S W D) fun _ _ _ => True).first ()))
      (fun x s => Hop.raise ((game (form pr S W D) fun _ _ _ => True).host x s)) outcome A) fun _ => none) fun o => indB (decide (Holds c o))).toReal := by
    rw [Hop.chance_eq, ← map_true, ← lazy_map]
    refine congrArg (fun p => (lazy Ora.law p (fun _ => none) true).toReal) (Eq.trans ?_ (Hop.play_map ..))
    exact congrArg (Hop.play _ _ · A) (funext₂ (last_outcome c))
  rw [law, law]
  refine ENNReal.toReal_mono (avg_finite _ _) (avg_le_avg fun u hu => ?_)
  have key : ∀ y ∈ u, Kept cp (y.1 i) := by
    rw [lazy_eq_lawWith, PMF.mem_support_map_iff] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    simp only [Hop.play, game, Hop.raise_lower] at hv
    erw [lawWith_seq, PMF.mem_support_bind_iff] at hv
    obtain ⟨y, hy, hv⟩ := hv
    erw [lawWith_seq, PMF.mem_support_bind_iff] at hv
    obtain ⟨r, hr, hv⟩ := hv
    have e : y.1.2.records = fun _ => RimeEarned.start :=
      lawWith_leaves (P := fun y : _ × Keygen.State (form pr S W D) => y.2.records = fun _ => RimeEarned.start) (by
        refine RimeCapped.Counts.leaves_bind (leaves_all (fun _ => RimeCapped.Counts.leaves_bind (leaves_all (fun _ => ?_) _)) _)
        exact (rfl : (fun _ => RimeEarned.start) = _)) _ y hy
    intro t ht
    obtain ⟨gid, eg⟩ := lawWith_leaves (seen _ _) _ v hv t ht
    have := rationed ρ pr S W D (A y.1.1) y.1.2 o cp e (ho _) (hc _) _ _ _ r hr (gid, i)
    rw [eg]
    exact ⟨this.1.trans hK, this.2⟩
  by_cases k : Holds (plainAt pr S W D w i) u
  · have k' : Holds (wonAt pr S W D cp w i) u := k.imp fun y a => ⟨a.1, key y a.1, a.2⟩
    simp [k, k']
  · simp [k, indB]
end RimeEarned.Keys
