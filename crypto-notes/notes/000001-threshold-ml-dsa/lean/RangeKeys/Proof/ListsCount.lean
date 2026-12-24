import RangeKeys.Proof.ListsPlan
import RangeKeys.Proof.GuardsCount
import RangeKeys.Proof.Counts
import RangeKeys.Proof.Top
/-! # The forger for one list as a layer, with its calls -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function Guard
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## The cost of a step -/
/-- The calls of hashes that the forger makes for a need. -/
def toll : Need G → ℕ
  | .hash _ | .commit .. | .test .. | .points _ | .spare .. => 1 | .sealed _ => 2
  | .openings .. => G.D | .response .. => 2 * G.D
theorem act_toll (hN : 1 ≤ G.N) (s : RangeKeys.State G) (κ l a) (x : Ask G) :
    (act s κ l a x).Spent toll ((G.N + 2) * G.Λ + 3 * G.N + 2) := by
  have hD : G.D ≤ G.N := by unfold Setting.D Setting.f; omega
  have one : G.Λ ≤ G.N * G.Λ := Nat.le_mul_of_pos_left _ hN
  have two {α : Type} (x : Bytes) (y : Out → Bytes) (z : Out → Out → α) :
      (needHash x >>= fun o => needHash (y o) >>= fun o' => pure (z o o') : Step G α).Spent toll 2 :=
    ⟨by simp [toll], fun _ => ⟨by simp [toll], fun _ => trivial⟩⟩
  have pd (π : Plan G) (w ops) : (pads κ π w ops).Spent toll (G.D * 1) :=
    spent_bind (b := 0) (spent_each fun _ => spent_call _ le_rfl) (fun _ => trivial) le_rfl
  have rs (s : RangeKeys.State G) (π v c) : (respond s κ l π v c).Spent toll (2 * G.D) := by
    unfold respond; split
    · exact spent_map (spent_call _ le_rfl)
    · trivial
  cases x with
  | deal =>
    simp only [act]; split
    · trivial
    · exact spent_bind (spent_each (a := 2) fun _ => spent_call _ le_rfl) (fun _ =>
        spent_bind (b := 0) (spent_each (a := 1) fun _ => spent_call _ le_rfl) (fun _ => trivial) le_rfl) (by nlinarith)
  | take i =>
    simp only [act]; split
    · exact spent_bind (b := 0) (spent_each (a := 2) fun _ => spent_call _ le_rfl) (fun _ => trivial) (by nlinarith)
    · trivial
  | give i cm => trivial
  | echoDeal d => trivial
  | spares =>
    simp only [act]; split
    · split
      · refine spent_bind (b := 0) (spent_each fun _ => spent_each (a := 1) fun _ => ?_) (fun _ => trivial) (by nlinarith)
        split
        · exact spent_call _ le_rfl
        · trivial
      · trivial
    · trivial
  | echoPlan π => trivial
  | openKey =>
    simp only [act]; split
    · split
      · exact spent_map (spent_call _ (by simp only [toll]; omega))
      · trivial
    · trivial
  | vouch ops terms =>
    simp only [act]; split
    · split
      · exact spent_bind (b := 0) (pd ..) (fun _ => trivial) (by omega)
      · trivial
    · trivial
  | request v msg sum =>
    simp only [act]; split
    · split
      · exact spent_bind (b := 0) (two ..) (fun _ => trivial) (by omega)
      · trivial
    · trivial
  | «open» v =>
    simp only [act]; split
    · split
      · exact spent_map (spent_call _ (by simp only [toll]; omega))
      · trivial
    · trivial
  | answer v ops =>
    simp only [act]; split
    · split
      · cases (s.proc κ l).known v with
        | some c => exact spent_mono (rs ..) (by omega)
        | none =>
          refine spent_bind (b := 2 + 2 * G.D) (pd ..) (fun x => ?_) (by omega)
          cases x with
          | none => trivial
          | some pad =>
            refine spent_bind (two ..) (fun _ => ?_) le_rfl
            split
            · exact rs ..
            · trivial
      · trivial
    · trivial
theorem via_spent {c : Q → ℕ} {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o (c x))
    {p : Prog Q R α} {n : ℕ} (h : p.Spent c n) : (p.via g).Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact .bind_le (hg x) (fun r => ih r (h.2 r)) (Nat.add_sub_of_le h.1).le
theorem dite_calls {o : Q → Bool} {c : Prop} [Decidable c] {p : c → Prog Q R α} {p' : ¬ c → Prog Q R α} {m : ℕ}
    (h : ∀ x, (p x).Calls o m) (h' : ∀ x, (p' x).Calls o m) : (dite c p p').Calls o m := by split; exacts [h _, h' _]

/-! ## Calls of hashes and messages below -/
/-- Marks calls of hashes below if `b` holds, and messages otherwise. -/
def mark (G : Setting) (X : Full.Dealing G) (b : Bool) : Full.Move (bare G) (bareDealing X) ⊕ Full.Point G X → Bool :=
  onBelow fun x => if b then x.isHash else !x.isHash
variable (L : Listing Y) (E : Fin G.f ↪ Party G) (a : Rho × Mat) (b : Bool)
theorem send_hash {x : Full.Move (bare G) (bareDealing X)} (h : x.isHash = true) : (send x).Calls (mark G X b) b.toNat :=
  (Prog.Calls.call _).mono (by cases b <;> simp [mark, h])
theorem send_other {x : Full.Move (bare G) (bareDealing X)} (h : x.isHash = false) : (send x).Calls (mark G X b) (!b).toNat :=
  (Prog.Calls.call _).mono (by cases b <;> simp [mark, h])
theorem keep_calls (z : Full.Point G X) : (keep z).Calls (mark G X b) 0 := .call_zero rfl 0
theorem tell_calls (κ l x) : (tell (X := X) L κ l x).Calls (mark G X b) (!b).toNat := send_other b rfl
/-- The points of the full game that are hashes. -/
def hashed {G : Setting} {X : Full.Dealing G} : Full.Point G X → Bool | .h _ | .g .. | .draw .. => true | _ => false
theorem mine_calls (z) : (mine (X := X) L z).Calls (mark G X b) (b.toNat * (hashed z).toNat) := by
  cases z
  case h | g | draw => exact (send_hash b rfl).mono (by simp [hashed])
  all_goals exact (keep_calls b _).mono (Nat.zero_le _)
theorem route_calls {G : Setting} {X : Full.Dealing G} (z : RangeKeys.Point G) : (Full.route (X := X) z).Calls hashed 1 := by
  cases z
  exacts [.call_one _, .call_one _,
    .bind_le (.call_zero rfl 0) (fun _ => .bind (.call_one _) fun _ => .bind (.call_zero rfl 0) fun _ => .pure _ 0) le_rfl]
theorem ownCode_calls {p : O L.on α} {k : ℕ} (h : p.Calls (fun _ => true) k) :
    (ownCode (X := X) L p).Calls (mark G X b) (b.toNat * k) := by
  have := Prog.Calls.via (k := 1) (g := Full.route (X := dealing X L)) (fun z => route_calls z) h
  exact .via (mine_calls L b) (one_mul k ▸ this)
theorem sealed_calls (e) : (ownCode (X := X) L (sealed a.2 e)).Calls (mark G X b) (b.toNat * 2) :=
  ownCode_calls L b (.bind (.call_one _) fun _ => .bind (.call_one _) fun _ => .pure _ 0)
theorem filled_calls (κ l π w) : (filledShares (X := X) L κ l π w).Calls (mark G X b) (b.toNat * G.D) :=
  (Prog.Calls.each fun _ => .ite (.map (ownCode_calls L b (.call_one _))) (.pure _ _)).mono (by rw [mul_one, mul_comm])
theorem meet_calls (n y) (x : Need L.on) : (meet (X := X) L E a n y x).Calls (mark G X b) (b.toNat * toll x) := by
  cases x with
  | hash x => exact ownCode_calls L b (.call_one _)
  | commit e op => exact ownCode_calls L b (.call_one _)
  | test e op => exact ownCode_calls L b (.map (.call_one _))
  | sealed e => exact .ite (sealed_calls L a b e) (.pure _ _)
  | points e => exact .ite (ownCode_calls L b (.map (.call_one _))) (.pure _ _)
  | spare e l => exact .ite (ownCode_calls L b (.map (.call_one _))) (.pure _ _)
  | openings κ π w l => exact .map (filled_calls ..)
  | response κ π v l c =>
    exact .bind_le (filled_calls ..) (fun _ => .bind (filled_calls ..) fun _ => .pure _ 0) (by simp only [toll]; ring_nf; rfl)
theorem flush_calls (s κ v π r) : (flush (X := X) L s κ v π r).Calls (mark G X b) (G.N * (!b).toNat) := by
  refine Prog.Calls.map (f := fun _ => ()) (.each fun j => .ite ?_ (.pure _ _))
  cases (s.proc κ j).req v
  exacts [.pure _ _, tell_calls ..]
theorem forward_calls (s κ l n) (x : Ask L.on) :
    (forward (X := X) L a s κ l n x).Calls (mark G X b) (b.toNat * (2 * G.Λ) + (G.N + 1) * (!b).toNat) := by
  have t {l x} : (tell (X := X) L κ l x).Calls (mark G X b) (b.toNat * (2 * G.Λ) + (G.N + 1) * (!b).toNat) :=
    (tell_calls ..).mono (by nlinarith [Nat.zero_le (b.toNat * (2 * G.Λ)), Nat.zero_le (G.N * (!b).toNat)])
  have fl {β γ : Type} {v π r l x} {f : Option (Ask.Value x) → γ} : (flush (X := X) L s κ v π r >>= fun _ =>
      f <$> tell L κ l x).Calls (mark G X b) (b.toNat * (2 * G.Λ) + (G.N + 1) * (!b).toNat) :=
    .bind_le (flush_calls ..) (fun _ => .map (tell_calls ..)) (by nlinarith [Nat.zero_le (b.toNat * (2 * G.Λ))])
  have oh {v x} {f : Option (Ask.Value x) → Got G} : (onHold (X := X) L s κ l v (f <$> tell L κ l x)).Calls (mark G X b)
      (b.toNat * (2 * G.Λ) + (G.N + 1) * (!b).toNat) := by
    unfold onHold; split; exacts [.ite (fl (β := Unit)) (.pure _ _), .pure _ _]
  cases x with
  | deal => exact .ite (.map t) (.pure _ _)
  | spares => rw [forward]; cases firstWith _; exacts [.pure _ _, .map t]
  | take i =>
    refine .map (.ite (.pure _ _) (.map (.ite (.ite ?_ t) (.pure _ _))))
    exact .bind_le (.each fun _ => sealed_calls L a b _) (fun _ => tell_calls ..)
      (by nlinarith [Nat.zero_le (G.N * (!b).toNat)])
  | give i cm => exact .map (.ite (.pure _ _) (.map (.ite t (.pure _ _))))
  | echoDeal d => exact .map (.ite (.pure _ _) (.map t))
  | echoPlan π => exact .map (.ite (.pure _ _) (.map (.ite t (.pure _ _))))
  | openKey => exact .map (.ite (.pure _ _) (.map t))
  | vouch ops terms => exact .map (.ite (.pure _ _) (.map (.ite t (.pure _ _))))
  | request v msg sum => exact .map (.ite (.pure _ _) (.pure _ _))
  | «open» v => exact .map (.ite (.pure _ _) oh)
  | answer v ops => exact .map (.ite (.pure _ _) oh)
/-- The cost of one request: calls of hashes, or messages. -/
def fare (G : Setting) (b : Bool) : ℕ := if b then (G.N + 4) * G.Λ + 3 * G.N + 4 else G.N + 2
theorem playTurn_calls (hN : 1 ≤ G.N) (κ s n) (t : Turn L.on (dealing X L)) :
    (playTurn L E a κ s n t).Calls (mark G X b) (fare G b) := by
  have msg : (!b).toNat ≤ fare G b := by cases b <;> simp [fare]
  have low {β : Type} {p : Full.Code L.on (dealing X L) β} (h : p.Calls hashed G.Λ) : (p.via (mine L)).Calls (mark G X b) (fare G b) :=
    (Prog.Calls.via (mine_calls L b) h).mono (by cases b <;> simp [fare]; nlinarith)
  have rd {z : Full.Point L.on (dealing X L)} (h : hashed z = false) : (Full.read z).Calls hashed 0 := .call_zero h 0
  cases t with
  | ask l x =>
    refine .ite (.pure _ _) (.bind_le (b := b.toNat * ((G.N + 2) * G.Λ + 3 * G.N + 2)) (forward_calls ..) (fun y => .map ?_) ?_)
    · cases b
      · exact (Count.via_quiet (g := meet L E a y.2 y.1) (fun z => (meet_calls L E a false _ _ z).mono (by simp)) _).mono
          (Nat.zero_le _)
      · exact (via_spent (fun z => (meet_calls L E a true _ _ z).mono (by simp)) (act_toll (G := L.on) hN ..)).mono (by simp)
    · cases b <;> simp [fare]; nlinarith
  | points i =>
    refine .ite (.map ((send_other b rfl).mono msg)) (.map (low ?_))
    exact .ite (.bind_le (Count.quiet_each fun _ => rd rfl) (fun _ => .bind (rd rfl) fun _ => .pure _ 0) (Nat.zero_le _)) (.pure _ _)
  | seeds l =>
    simp only [playTurn]; split
    · refine .ite (.bind_le (send_other b rfl) (fun _ => .bind (.each fun _ => send_other b rfl) fun _ =>
        .map (Count.quiet_each fun _ => Count.quiet_each fun _ => .ite (.ite (.map (keep_calls b _)) (.pure _ 0)) (.pure _ 0))) ?_)
        (.pure _ _)
      cases b <;> simp [fare]; omega
    · exact .pure _ _
  | scores i φ =>
    refine .ite (.map ((send_other b rfl).mono msg)) (.map (low ?_))
    exact .ite (.bind_le (Count.quiet_each fun _ => rd rfl) (fun _ => .bind (.each fun _ => route_calls _) fun _ =>
      .bind (rd rfl) fun _ => .pure _ 0) (by simp)) (.pure _ _)
theorem lowH_calls {p : P α} {w : ℕ} (h : p.Calls (fun _ => true) w) : (lowH (X := X) p).Calls (mark G X b) (b.toNat * w) :=
  .via (fun _ => (send_hash b rfl).mono (by simp)) h

/-! ## The layer -/
def wrap (Y : Pool G) (X : Full.Dealing G) : Layer ((Rho × Mat) × (Fin Y.n → G.Γ.PK)) (Move.Reply (Y := Y) (X := X)) (Forgery Y)
    ((Rho × Mat) × Keys (bare G)) (Full.Move.Reply (G := bare G) (X := bareDealing X)) (RangeKeys.Forgery (bare G)) where
  σ := ((Rho × Mat) × (Fin Y.n → G.Γ.SK)) × State Y × Notes G
  Z := Full.Point G X
  V := Full.Point.Ans
  ν := Full.Point.law
  first i := (fun k => ((i.1, fun j => (k j).1), (i.1, fun j => (k j).2), .empty, fun _ _ => none)) <$>
    each Y.n fun _ => lowH G.Γ.keygen
  host x u := (fun r => (r.1, u.1, r.2)) <$> plays E u.1.1 u.1.2 x u.2
  last f _ := pure ⟨f.pk, [], f.who, fun _ => (), f.msg, f.sigs⟩
theorem toFull_eq (𝒜 : Adversary Y X) : toFull E 𝒜 = (wrap E Y X).run 𝒜 := by
  funext i
  refine congrArg (aside _) (Eq.trans (congrArg (Prog.bind _) (funext fun k => ?_)) (Law.map_bind ..).symm)
  have e := serve_abs (fun u : State Y × Notes G => ((i.1, fun j => (k j).2), u)) (h := plays E i.1 fun j => (k j).2)
    (h' := (wrap E Y X).host) (fun _ _ => rfl) (𝒜 (i.1, fun j => (k j).1)) (.empty, fun _ _ => none)
  refine Eq.trans ?_ (congrArg (Prog.bind · fun r => (wrap E Y X).last r.1 r.2) e)
  refine Eq.trans ?_ (Law.map_bind _ _ _).symm
  rfl
theorem wrap_profile : (wrap E Y X).Profile Move.isHash Full.Move.isHash id := fun x u hx => by
  cases x with
  | hash y => exact ⟨send (.base (.hash y)), rfl, fun k => weigh_below rfl le_rfl⟩
  | commit e op => exact ⟨send (.base (.commit (label (G := G) (Y := Y) (Y.named e.1) e) op)), rfl, fun k => weigh_below rfl le_rfl⟩
  | draw e σ => exact ⟨send (.draw (label (G := G) (Y := Y) (Y.named e.1) e) σ), rfl, fun k => weigh_below rfl le_rfl⟩
  | _ => cases hx
variable {E} {w : ℕ}
theorem wrap_own (h : Y.Fit E w) {𝒜 : Adversary Y X} {n : ℕ} (hA : Sends Move.isHash 𝒜 n) :
    (wrap E Y X).Own Move.isHash (mark G X b) 𝒜 ((fare G b + b.toNat * ((Y.n + 1) * w)) * (n + 2)) := by
  have spend {β : Type} {p : Lower G X β} {k : ℕ} (hp : p.Calls (mark G X b) k) : Law.Spends (mark G X b) p k fun _ _ => True :=
    spends_of hp.law (RangeKeys.leaves_true p)
  refine (Hop.owns _ _ _ _ _ _ _ _ (wrap E Y X) _ _ 𝒜 n hA).1 (fun _ => True) _ ⟨fun i => spend ?_, fun x u hx _ => spend (.map ?_),
    fun _ _ _ => trivial⟩
  · exact .map ((Prog.Calls.each fun _ => lowH_calls b h.base.calls.1).mono (by nlinarith [Nat.zero_le (fare G b), Nat.zero_le (b.toNat * w)]))
  · cases x with
    | hash | commit | draw => exact absurd rfl hx
    | «open» κ L => exact .pure _ _
    | turn L κ t => exact .ite (.map ((playTurn_calls L E _ b h.base.size.1 ..).mono (Nat.le_add_right ..))) (.pure _ _)
    | sign j m =>
      exact .ite (.map ((lowH_calls b (h.base.calls.2.1 _ _)).mono
        (by nlinarith [Nat.zero_le (fare G b), Nat.zero_le (b.toNat * (Y.n * w))]))) (.pure _ _)
theorem toFull_asks (h : Y.Fit E w) {𝒜 : Adversary Y X} {n m : ℕ} (hA : Asks 𝒜 n m) : Full.Asks (toFull E 𝒜) (sent G n) m := by
  have o2 : (wrap E Y X).Own Move.isHash (onBelow (!Full.Move.isHash ·)) 𝒜 (sent G n) := by
    have := wrap_own (X := X) false h hA.1
    simp only [fare, Bool.false_eq_true, if_false, Bool.toNat_false, zero_mul, add_zero] at this
    exact this
  refine ⟨toFull_eq E 𝒜 ▸ (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (wrap_profile E)).2.1 𝒜 _ o2, fun i => ?_⟩
  exact RangeKeys.leaves_bind (leaves_serve (P := (·.sigs.length ≤ m)) (leaves_any _ fun _ => RangeKeys.leaves_bind
    (leaves_serve (hA.2 _) _ _) fun _ h => by exact h) _ _) fun _ h => by exact h
theorem counts : Counts := by
  intro G Y X E w h 𝒜 n m v hA hv
  have o1 : (wrap E Y X).Own Move.isHash (onBelow Full.Move.isHash) 𝒜 (Y.added w n) := by
    have := wrap_own (X := X) true h hA.1
    simp only [fare, if_true, Bool.toNat_true, one_mul] at this
    exact this
  obtain ⟨k⟩ := nonempty_of_prog G.Γ.keygen
  exact ⟨toFull_asks h hA,
    toFull_eq E 𝒜 ▸ rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (wrap_profile E) ⟨((0, 0), fun _ => k.2), .empty, fun _ _ => none⟩ 𝒜 v _ o1 hv⟩
end RangeKeys.Lists
