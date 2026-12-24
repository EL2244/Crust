import MoulinCores.Witness.Wire.FirstBeside.Coordinator
import MoulinCores.Witness.Wire.FirstRun.Hosts
import MoulinCores.Witness.Wire.Beside.Steps

/-! # The first kind: sums of messages, and the hosts under fixed oracles -/
noncomputable section
namespace MoulinCores.Wire.First.Witness.Beside
open Common Common.KeyOnly SeedEngine Finset Function Classical Ends
open Relay (withG half blank Plain)
open Outer (early noiseAfter Sent)
open Wire.Witness (topOf)
open Wire.Witness.Run (lawWith_each_pure Asks)
open Run (fixed_early Passes Aside Same)
variable {p : Profile} {R : Rings p} {α : Type}

/-! ## Entries whose senders have all sent -/
section Parts
variable {panel : p.Crew → Finset p.Party} {g : (z : Table R) → z.Val} {C C' S : Finset p.Party} {J : Job R} {ε : ℝ}
theorem fine (h : Fits panel C C' R ε) : Mid.Fine (R := R) panel C C' ε := ⟨h.profile, h.rings, h.within, h.size⟩
/-- The entries of `j` among the senders `O`. -/
def entry (panel : p.Crew → Finset p.Party) (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (J : Job R) (l : Label R) (j : p.Party)
    (O : Finset p.Party) : l.Msg :=
  term panel C' J.crew J.named (drawn g l.kit) J.base.values (J.noise j)
    (Places.join (∑ i ∈ (panel J.crew \ p.signers J.crew) \ C, pads g l.kit J.nonce i j)) (own g j l) j l O +
  ∑ i ∈ (O \ C).erase j, signed j i (g (.pads l) s(j, i))
/-- On zero points the terms and the products of a party in `C⁺` are zero. -/
theorem products_zero (h : Fits panel C C' R ε) {j : p.Party} (hj : j ∈ C') (O : Finset p.Party) (s : Hidden R) (o : R.Values) :
    products C' O {} s o j = ⟨0, 0, 0⟩ := by
  simp only [products, twin_mem h hj, Rings.Outputs.zip, Sums.point_mem h.rings.slots hj, Pi.zero_apply, mul_zero, Prod.fst_zero, Prod.snd_zero, zero_mul]
  rfl
theorem term_zero (h : Fits panel C C' R ε) {j : p.Party} (hj : j ∈ C') (c : p.Crew) (s : Hidden R) (l : Label R) (O : Finset p.Party) :
    term panel C' c {} s 0 0 ⟨0, 0, 0⟩ 0 j l O = 0 := by
  have w : R.weighted C' O j default 0 = 0 := by
    simp only [Rings.weighted, Rings.Outputs.zip, Sums.point_mem h.rings.slots hj]
    change (⟨fun _ => _ * 0, fun _ => _ * 0, fun _ => _ * 0, fun _ => _ * 0, fun _ => _ * 0, fun _ => _ * 0, _ * 0, fun _ => _ * 0⟩ : R.Values) = _
    simp only [mul_zero]; rfl
  have z (v : View) : (⟨0, 0, 0⟩ : Products R).weigh v = 0 := map_zero (weighs v)
  have sc {S : Type} [CommRing S] {n : ℕ} (x : Chal) : scale x (0 : Vec n S) = 0 := funext fun i => by simp [scale, ringMul]
  cases l with
  | top a m => funext e; simp only [term, w]; exact map_zero _
  | stage a n v =>
    simp only [term, w, Sums.point_mem h.rings.slots hj]
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun i => Prod.ext ?_ ?_))
    · change R.prLow (0 - 16 * scale v.chal (0 : Vec 6 _) i) = 0; simp [sc]
    · have := congrArg Prod.fst (z v)
      change (0 : R.Values).masked v.chal - _ * 0 = 0 at this
      rw [mul_zero, sub_zero] at this
      change R.prMask _ = 0; rw [this, map_zero]
    · exact (congrArg₂ (· + ·) (mul_zero _) (sum_eq_zero fun k _ => (congrArg _ (mul_zero _)).trans (mul_zero _))).trans (add_zero _)
    · exact mul_zero _
  | «open» a v => simp only [term, products_zero h hj, twin_mem h hj, z, Pi.zero_apply, mul_zero, sub_zero]
  | answer a v e =>
    simp only [term, w, products_zero h hj, twin_mem h hj, Pi.zero_apply, mul_zero, sub_zero, add_zero, ite_self, zero_add]
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    change R.prLow (scale v.chal (0 : Vec 5 _) i) = 0; simp [sc]
theorem known_zero (h : Fits panel C C' R ε) (z : J.named = {}) (l : Label R) : Witness.known panel C C' J l = 0 :=
  sum_eq_zero fun i hi => by rw [z]; exact term_zero h (h.within (mem_inter.1 hi).2) ..
theorem sum_entry (h : Fits panel C C' R ε) (z : J.named = {}) (l : Label R) (O : Finset p.Party) : ∑ j ∈ O \ C, entry panel g C C' J l j O =
    Mid.Algebra.honest panel C C' J (drawn g l.kit) (fun j => ∑ i ∈ (panel J.crew \ p.signers J.crew) \ C, pads g l.kit J.nonce i j)
      (own g · l) l O + First.known panel C C' J.crew J.named l O := by
  have s := SeedEngine.Proof.Pad.sum_signed (O \ C) (g (.pads l))
  have k : First.known panel C C' J.crew J.named l O = 0 := sum_eq_zero fun i hi => by rw [z]; exact term_zero h (h.within (mem_inter.1 hi).2) ..
  simp only [entry, sum_add_distrib, s, Mid.Algebra.honest, k]
  rfl
/-- A sum over honest senders of entries that vanish outside `O`. -/
theorem sum_open {A : Type} [AddCommMonoid A] {O : Finset p.Party} (hi : O \ C ⊆ S) (hS : Disjoint S C) {f f' : p.Party → A}
    (out : ∀ j, j ∉ O → f j = 0) (ins : ∀ j ∈ O, f j = f' j) : ∑ j ∈ S, f j = ∑ j ∈ O \ C, f' j :=
  (sum_subset hi fun j hj hj' => out j fun x => hj' (mem_sdiff.2 ⟨x, disjoint_left.1 hS hj⟩)).symm.trans
    (sum_congr rfl fun j hj => ins j (mem_sdiff.1 hj).1)
theorem openers_lt (h : Fits panel C C' R ε) (c b) : p.f < #(p.openers c b) := (h.profile.openers c b).2
theorem part_top (h : Fits panel C C' R ε) (z : J.named = {}) (hS : Disjoint S C) (a m) {i : Place} (hi : p.openers J.crew (p.slot i) \ C ⊆ S) :
    topOf J.fixed.lead (∑ j ∈ S, (Label.top a m).shown j (sent panel g C C' J j (.top a m))) i = J.fixed.arc i := by
  have : ∀ k, (∑ j ∈ S, (Label.top a m).shown j (sent panel g C C' J j (.top a m))) (i, k) = R.split (J.fixed.arc i - J.fixed.lead i) k := fun k => by
    have e := congrFun ((sum_entry (g := g) h z (.top a m) (p.openers J.crew (p.slot i))).trans
      (Mid.Algebra.sum_top (fine h) J _ _ _ (openers_lt h _ _) a m)) (i, k)
    refine Eq.trans ?_ e
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_open hi hS (fun j hj => if_neg hj) fun j hj => if_pos hj
  simp only [topOf, this]
  rw [leftInverse_invFun h.rings.split, add_sub_cancel]
theorem part_low (h : Fits panel C C' R ε) (z : J.named = {}) (hS : Disjoint S C) (a s v) {i : Place} (hs : p.stage (p.slot i) = s) (hi : p.openers J.crew (p.slot i) \ C ⊆ S) :
    (∑ j ∈ S, (Label.stage a s v).shown j (sent panel g C C' J j (.stage a s v))).1 i = J.base.low v.chal i := by
  have e := congrArg (·.1 i) ((sum_entry (g := g) h z (.stage a s v) (p.openers J.crew (p.slot i))).trans
    (Mid.Algebra.sum_stage (fine h) J _ _ _ (openers_lt h _ _) a s v))
  refine Eq.trans ?_ e
  rw [Prod.fst_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_apply]
  exact sum_open hi hS (fun j hj => if_neg fun x => hj x.2) fun j hj => if_pos ⟨hs, hj⟩
theorem part_mask (h : Fits panel C C' R ε) (z : J.named = {}) (a v) :
    (∑ j ∈ p.signers J.crew \ C, (Label.stage a p.last v).shown j (sent panel g C C' J j (.stage a p.last v))).2.1 = J.base.masked v.chal := by
  have e := congrArg (·.2.1) ((sum_entry (g := g) h z (.stage a p.last v) (p.signers J.crew)).trans
    (Mid.Algebra.sum_stage (fine h) J _ _ _ (Mid.Algebra.signers_lt (fine h) _) a p.last v))
  refine Eq.trans ?_ e
  simp only [Prod.fst_sum, Prod.snd_sum]
  exact sum_congr rfl fun j _ => by simp only [Label.shown, sent, inner, Label.gather, if_true]; rfl
end Parts

/-! ## The hosts -/
/-- The signers on the ideal steps. -/
def onSteps (C : Finset p.Party) (H : Bytes → Out) (N : Counts) (key : Key) := under (withG H (Vault.answer (p := p) key))
  (fun (x : Bytes ⊕ Call p) (B : Book p) => (match x with
    | .inl x => (·, B) <$> MoulinCores.hash x | .inr x => Book.step C N x B : MoulinCores.Code p (Two (fun _ => Out) Call.Reply x × Book p)))
theorem onSteps_hash (C : Finset p.Party) (H N key z s) : onSteps C H N key (.inl z) s = .pure (H z, s) := by
  simp only [onSteps, under, lawWith_map, MoulinCores.hash, lawWith_call, withG, PMF.pure_map]
theorem steps_eq {C : Finset p.Party} {H N key B V} (x : Call p) : onSteps C H N key (.inr x) (B, V) =
    (lawWith (withG H (Vault.answer key)) (Book.step C N x B) V).map fun r => (r.1.1, r.1.2, r.2) := rfl
variable (panel : p.Crew → Finset p.Party) (H : Bytes → Out) (g : (z : Table R) → z.Val) (C' : Finset p.Party) (N : Counts) (key : Key)
  (c : p.Crew) (ν : Name) (C : Finset p.Party)
/-- The game on messages. -/
def onWire (x : Bytes ⊕ Move R) (s : State R) := fixed (oracles H g) (gameHost panel C C' N key x s)
/-- The clerk beside it. -/
def onClerk := under (onWire panel H g C' N key C) (clerk panel c ν C)

theorem played_eq (A : Adversary p α) : fixed (oracles H g) (played panel C C' N key (Prod.fst <$> A.serve (clerk panel c ν C) {})) =
    (lawWith (onClerk panel H g C' N key c ν C) A ({}, {})).map fun r => (r.1, r.2.2) := by
  rw [show played panel C C' N key (Prod.fst <$> A.serve (clerk panel c ν C) {}) =
    (Prod.fst <$> A.serve (clerk panel c ν C) {}).serve (gameHost panel C C' N key) {} by
      unfold played; congr 1, Wire.Witness.Run.fixed_serve, lawWith_map, lawWith_serve, PMF.map_comp]; rfl
theorem onClerk_hash (z s) : onClerk panel H g C' N key c ν C (.inl z) s = .pure (H z, s) := by
  simp only [onClerk, under, clerk, lawWith_map, play, lawWith_call]
  rw [show onWire panel H g C' N key C (.inl z) s.2 = .pure (H z, s.2) from rfl, PMF.pure_map, PMF.pure_map]

theorem fixed_sends (s : State R) (q j l) : fixed (oracles H g) (s.send panel C C' key q j l) =
    .pure (sent panel g C C' (Ends.jobOf key s.desk s.vault s.noise q l) j l) := by
  rw [← send_job]; exact (fixed_send panel g C C' _ H j l 0 (.pool 0)).1
/-- The message or the test of a step. -/
def outcome {β : Type} (r : β) (s : State R) (reply : Tag R) : Option ((p.Party × Label R) × Request p) → Option (Name × p.Party × View) →
    (β × Option ((l : Label R) × l.Msg) × Prop) × State R
  | some ((j, l), q), _ => let m := sent panel g C C' (Ends.jobOf key s.desk s.vault s.noise q l) j l
    ((r, some ⟨l, l.shown j m⟩, False), { s with kept := keep s.kept j l m })
  | none, some (a, j, v) => ((r, none, Passes g C' s reply a j v), { s with desk := check s.desk a j (Passes g C' s reply a j v) })
  | none, none => ((r, none, False), s)
theorem fixed_sending {β : Type} (r : β) (s : State R) (reply t u) :
    fixed (oracles H g) (sending panel C C' key r s reply t u) = .pure (outcome panel g C' key C r s reply t u) := by
  rcases t with _ | ⟨⟨j, l⟩, q⟩
  · rcases u with _ | ⟨a, j, v⟩ <;> rfl
  · simp only [sending, Threshold.Witness.fixed_map, fixed_sends, PMF.pure_map]; rfl
theorem clerk_call {x : Call p} (hx : ¬ Asks x) (T : Tally R) : clerk panel c ν C (.inr x) T =
    T.readBy c C x <$> play (.inr (.call x zeros 0 (T.reply x))) := by
  cases x with
  | act n y => cases y <;> first | rfl | exact (hx trivial).elim
  | _ => rfl
/-- The result of a call beside the clerk, from the result of the book's step. -/
def after (T : Tally R) (s : State R) (x : Call p) (o : (x.Reply × Book p) × Vault p) : x.Reply × Tally R × State R :=
  let W' := s.desk.note zeros 0 o.1.2 x o.1.1
  let u := outcome panel g C' key C o.1.1 ⟨W'.1, o.2, noiseAfter s.vault o.2 s.noise x, s.kept⟩ (T.reply x) (toSend o.1.2 W'.2) (testing o.1.2 x o.1.1)
  ((T.readBy c C x u.1).1, (T.readBy c C x u.1).2, u.2)
theorem onClerk_call {x : Call p} (hx : ¬ Asks x) (T : Tally R) {s : State R} (ad : s.desk.Admits N x) :
    onClerk panel H g C' N key c ν C (.inr x) (T, s) =
      (lawWith (withG H (half key)) (Book.step C N x s.desk.book) s.vault).map (after panel g C' key c C T s x) := by
  simp only [onClerk, under, clerk_call _ _ _ _ hx, lawWith_map, play, lawWith_call, PMF.map_comp]
  rw [onWire, gameHost, move_call, if_pos ad, Threshold.Witness.fixed_bind, fixed_early, PMF.map_bind]
  simp only [fixed_sending, PMF.pure_map]
  rfl
theorem onClerk_refused {x : Call p} (hx : ¬ Asks x) (T : Tally R) {s : State R} (ad : ¬ s.desk.Admits N x) :
    onClerk panel H g C' N key c ν C (.inr x) (T, s) = .pure ((T.readBy c C x (Call.refuse x, none, False)).1,
      (T.readBy c C x (Call.refuse x, none, False)).2, s) := by
  simp only [onClerk, under, clerk_call _ _ _ _ hx, lawWith_map, play, lawWith_call, PMF.map_comp]
  rw [onWire, gameHost, move_call, if_neg ad]
  exact PMF.pure_map ..

/-! ## Moves that leave the book and the vault -/
theorem aside_step {x : Bytes ⊕ Move R} (hx : Aside x) (s : State R) : ∀ r ∈ (onWire panel H g C' N key C x s).support, Same s r.2 := by
  have ends {β : Type} {m : Code R (β × State R)} (h : Outer.Ends (fun r => Same s r.2) m) : ∀ r ∈ (fixed (oracles H g) m).support, Same s r.2 := by
    intro r hr
    have := h.support (σ := Unit) (fun z u => .pure (oracles H g z, u)) () (r, ())
    rw [Threshold.Witness.lawWith_fixed] at this
    exact this ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  refine ends ?_
  rcases x with z | z | _ | ⟨j, y, n⟩ | ⟨a, j, e⟩
  · exact (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => ⟨rfl, rfl⟩) _)
  · exact (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => ⟨rfl, rfl⟩) _)
  · exact hx.elim
  · simp only [gameHost, move]; split_ifs
    · exact (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => ⟨rfl, rfl⟩) _)
    · exact ⟨rfl, rfl⟩
  · simp only [gameHost, move]; split
    · split_ifs
      · exact ⟨rfl, rfl⟩
      · exact (Outer.Ends.seq_iff _ _).2 (Outer.Ends.all (fun _ => ⟨rfl, rfl⟩) _)
    · exact ⟨rfl, rfl⟩
theorem aside_run {m : Player R α} (hm : Only Aside m) (s : State R) : ∀ r ∈ (lawWith (onWire panel H g C' N key C) m s).support, Same s r.2 := by
  induction m generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, rfl⟩
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hm b hb) s r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have e := aside_step panel H g C' N key C hm.1 s b hb
    have e' := ih b.1 (hm.2 b.1) b.2 r hr
    exact ⟨e'.1.trans e.1, e'.2.trans e.2⟩

end MoulinCores.Wire.First.Witness.Beside
