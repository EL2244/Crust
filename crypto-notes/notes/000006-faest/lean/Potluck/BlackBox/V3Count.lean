import Potluck.BlackBox.V3Final
/-! Query counts of the reductions to v3, and the case of a 32-bit counter. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
open Ctx (tg hasTag)
variable {C : Ctx} {α : Type} {N e w : Nat} {A : C.PreForger} {pk : PK C.P} {q : Tag → Nat} {t : Tag}

theorem count_each {S : Sig} {b : S.Q → Bool} {f : Fin N → Prog S α} {c} (h : ∀ j, AtMost b (f j) c) : AtMost b (each N f) (N * c) := by
  induction N with
  | zero => trivial
  | succ n ih => rw [Nat.succ_mul]; exact (ih fun _ => h _).bind fun _ => (h _).map _

theorem count_rebuild (σ) : AtMost (S := C.O) (hasTag t) (rebuild C pk σ) (tg .Hlbl t + Single.Count.costDraft C t) := by
  simp only [rebuild, Single.Count.costDraft, Ctx.label, bind_eq, pure_eq]
  exact (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_uhash _).bind fun _ =>
    (Ctx.atMost_reconstruct ..).bind fun _ => (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).map _

theorem count_renamed {m} {b : Query → Bool} {ρ} (h : ∀ x, b (ρ x) = b x) {p : Prog (RO m) α} {n} (hp : AtMost (S := RO m) b p n) :
    AtMost (S := RO m) b (renamed ρ p) n := hp.lift fun x => by rw [← h]; exact atMost_ask (S := RO m) (p := b) (ρ x)

theorem count_collect {b : Ctx.WQ → Bool} (fuel n l) : AtMost (S := C.WSig) b (collect C fuel n l) (fuel * if b (.sign []) then 1 else 0) := by
  induction fuel generalizing n l with
  | zero => trivial
  | succ f ih =>
    cases n; trivial
    rw [collect, Nat.succ_mul, Nat.add_comm (f * _)]
    exact AtMost.bind (a := askSign C) (atMost_ask (S := C.WSig) (p := b) (.sign [])) fun _ => by split <;> exact ih _ _

variable [NeZero N]

theorem count_attack (hA : C.PreBounded A q N 0) (sigs t) : AtMost (S := C.O) (hasTag t) (attack C e w N A pk sigs)
    (N * (tg .Hlbl t + Single.Count.costDraft C t) + (Single.Count.costPlay C q (N + 0) t + 0 * (N + 0)
      + (tg .H20 t + (tg .Hlbl t + Single.Count.costDraft C t)))) := by
  simp only [attack, parse, Ctx.digest, bind_eq, pure_eq]
  refine (count_each fun _ => count_rebuild _).bind fun ps => AtMost.bind ?_ fun _ =>
    ((Ctx.atMost_hash ..).bind fun _ => (count_rebuild _).map _).map _
  exact pool_atMost _ (fun l x => (atMost_ask (S := C.O) (p := hasTag t) _).mono (by simp [route_tag])) (fun _ _ => atMost_pure _ _)
    (Single.play_ro hA true pk t) (Single.play_fin hA true pk) _

theorem cheap_reduce (hA : C.PreBounded A q N 0) {fin : _ → Prog C.O α} (hf : ∀ r t, AtMost (S := C.O) (hasTag t) (fin r) (C.signCost t)) :
    Cheap C q N (reduce C e w N A pk fin) := by
  have go (b : Ctx.WQ → Bool) (P : Query → Bool) {n m} (hb : ∀ x, b (.ro x) = P x) (hs : ∀ x, P (swapLabel C pk x) = P x)
      (h1 : ∀ sigs, AtMost (S := C.O) P (attack C e w N A pk sigs) n) (h2 : ∀ r, AtMost (S := C.O) P (fin r) m) :
      AtMost (S := C.WSig) b (reduce C e w N A pk fin) (2 * N * (if b (.sign []) then 1 else 0) + (n + m)) :=
    (count_collect ..).bind fun _ => ((count_renamed hs (h1 _)).bind h2).lift fun x => by
      rw [← hb]; exact atMost_ask (S := C.WSig) (p := b) (.ro x)
  have none b hb := go b (fun _ => false) hb (fun _ => rfl) (fun _ => Single.Count.never _) fun _ => Single.Count.never _
  have one t (a : Tag.H20 ≠ t) (b : Tag.Hlbl ≠ t) := go (Ctx.WQ.isRO t) (hasTag t) (fun _ => rfl)
    (fun x => by rcases swap_tag pk x with h | h | h <;> simp [hasTag, h, a, b]) (count_attack hA · t) (hf · t)
  have two := go (fun x => x.isRO .H20 || x.isRO .Hlbl) (fun x => hasTag .H20 x || hasTag .Hlbl x) (fun _ => rfl)
    (fun x => by rcases swap_tag pk x with h | h | h <;> simp [hasTag, h])
    (fun s => atMost_or (fun _ => Bool.or_eq_true_iff.1) (count_attack hA s .H20) (count_attack hA s .Hlbl))
    fun r => atMost_or (fun _ => Bool.or_eq_true_iff.1) (hf r .H20) (hf r .Hlbl)
  refine ⟨(none _ fun _ => rfl).mono ?_, (none _ fun _ => rfl).mono ?_, two.mono ?_, (one .H23 nofun nofun).mono ?_,
    (one .H3 nofun nofun).mono ?_, (one .H7 nofun nofun).mono ?_⟩ <;> clear go none one two <;>
    simp [Ctx.WQ.isSign, Ctx.WQ.isRO, signsOther, Single.Count.costPlay, Single.Count.costVerify, Single.Count.costDraft, Ctx.costRec,
      tg, Ctx.signCost] <;> omega

omit [NeZero N]

theorem resources : Resources := fun C e M N _ q pk => by
  refine ⟨fun A hA => ?_, fun A hA => cheap_reduce hA fun _ _ => atMost_pure _ _⟩
  have h w := cheap_reduce (e := e) (w := w) (pk := pk) hA (fin := forge C e pk) fun r t => by
    unfold forge; split
    · exact (count_renamed (fun x => by unfold widen; split <;> simp [hasTag, *]) (Ctx.atMost_sign t ..)).map _
    · exact atMost_pure _ _
  simp only [Cheap, wideForger, atMost_unif]
  exact ⟨fun _ => (h _).1, fun _ => (h _).2.1, fun _ => (h _).2.2.1, fun _ => (h _).2.2.2.1, fun _ => (h _).2.2.2.2.1, fun _ => (h _).2.2.2.2.2⟩

theorem widen_zero {m} (hi : BitVec 0) (p : Prog (RO m) α) : renamed (widen hi) p = p := by
  rw [show widen hi = id from funext fun ⟨t, x⟩ => by unfold widen; split <;> simp_all [toBits]]
  exact lift_id p

theorem widthZeroIsV3 : WidthZeroIsV3 := fun C => by
  have h : wideOracles C 0 = C.wireOracles false := by
    funext k pk q s; cases q <;> simp only [wideOracles, widen_zero]
  have z (hi : BitVec 0) : (hi == 0#0) = true := beq_iff_eq.2 (BitVec.of_length_zero)
  refine ⟨h, fun _ _ _ _ => widen_zero .., fun B => ?_⟩
  simp only [wideSufGame, Ctx.advSUFWire, h, widen_zero, z, Bool.true_and, bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind']

end Faest.BlackBox.V3
