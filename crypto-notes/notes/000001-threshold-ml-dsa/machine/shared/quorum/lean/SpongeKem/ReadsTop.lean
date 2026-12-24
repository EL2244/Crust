import SpongeKem.ReadsRed
import SpongeKem.ReadsFair
import SpongeKem.ReadsNames
import SpongeKem.Cast
import SpongeKem.Bud
import SpongeJoin.Top
import Sponge.OKemGives
/-! The adversaries against ML-KEM read the tables a bounded number of times. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO E2E.AK E2E.AX E2E.AO Spec
open Perm (Reads toQ ofA toO ofO encAt mlkemAt)

section
variable {L : Kem1} {enc : Tbl → L.EK → AK.Ky → L.CT × AK.Ky} (cd : Codec) {k : Nat}
  (he : ∀ e x, ∃ P : Orc (L.CT × AK.Ky), P.Budget (fun _ => 1) (2 ^ 8) ∧ ∀ O, Gives O P (enc O e x))
include he
theorem Rd.sealed {Q A α : Type} (e x) (F : L.CT × AK.Ky → Prog Q A α) : Rd nil nil (2 ^ 8) fun O => F (enc O e x) :=
  let ⟨_, a, b⟩ := he e x
  .more (Rd.peek a b (K := fun _ => F) fun _ => .zero (k := 0) _) (Nat.le_of_eq (Nat.zero_add _))
theorem fairE_rd (s q) : Rd nil nil (2 ^ 8 * q.isOwn) fun O => fairE (enc O) cd s q := by
  refine .ite (Rd.map (m := nil) ?_ _ fun _ => Nat.le_refl _) .fail
  cases q with
  | encTo sv tk i j e =>
    simp only [boxE]
    split
    · exact .zero _
    · exact .coin _ fun x _ => .sealed he e x fun r => ISt.again { s.2 with encs := (_, (r.1, .val (bytesOf r.2))) :: s.2.encs } (r.1, .val (bytesOf r.2))
  | _ => exact .zero _
theorem boxNE_rd (s q) : Rd nil nil (2 ^ 8 * q.cost isKem 0) fun O => boxNE (enc O) cd s q := by
  rcases q with q | _ | _
  · cases q with
    | encTo sv tk i j e =>
      refine .pass (fun a => ?_) rfl
      cases a with
      | inl z => exact .sealed he e _ fun r => .ret (BAA.a (.ct r.1 s.names.length), NSt.push { s with decd := r.1 :: s.decd } (.val (bytesOf r.2)))
      | inr _ => exact .fail
    | _ => exact .zero _
  all_goals exact .zero _
omit he in
theorem runE_rd {c} {F : Tbl → AP L Bool} (h : Rd c nil k F) (hb : ∀ s q, Rd nil nil (c q) fun O => boxNE (enc O) cd s q) (s) :
    Rd nil nil k fun O => runE (enc O) cd true (F O) s := by
  induction h generalizing s enc with
  | ret x a => exact .ret x a
  | @ask k q _ _ ih =>
    simp only [runE]
    refine .more (((hb s q).frame k).bind fun r => .more (k' := k) ?_ (Nat.le_add_left ..)) (Nat.le_of_eq (Nat.add_comm ..))
    split
    · exact .zero _
    · exact ih _ hb _
  | coin d _ ih => exact .coin d fun b e => ih b e hb s
  | more _ l ih => exact .more (ih hb s) l
  | read p _ ih => exact .read p fun y => ih y (enc := fun O => enc (setAt O p y)) (fun s q => (hb s q).set p y) s
end
attribute [local irreducible] KemO.encaps Kem.Ora.encaps key32 in
theorem enc_local (e x) : ∃ P : Orc (Bytes × AK.Ky), P.Budget (fun _ => 1) (2 ^ 8) ∧ ∀ O, Gives O P (encAt O e x) :=
  ⟨(KemO.encaps e (bytesOf x)).map fun r => (r.2, key32 r.1), (Orc.budget_map (Kem.Ora.encaps_budget ..) _).mono (by decide),
    fun O => Gives.map (Kem.Ora.encaps_gives O e (bytesOf x)) fun r => (r.2, key32 r.1)⟩
theorem stopA_tR {L : Kem1} (Z : Alt L) {α : Type} (T : Prog (RCmdA L) (RAnsA L) α) : stopA (tR Z T) = tR Z (stopA T) := by
  induction T with
  | ret x => rfl
  | coin d k ih => exact congrArg _ (funext ih)
  | ask q k ih =>
    rw [tR_ask, stopA, stopA, tR_ask]
    refine congrArg _ (funext fun a => ?_)
    rw [show isCutA (tCA Z q) a = isCutA q (bAnsA Z a) by
      rcases q with q | _ <;> rcases a with a | _ <;> first | rfl | exact congr (congrArg and (by cases q <;> rfl)) (by cases a <;> rfl)]
    split
    · rfl
    · exact ih _
theorem fixed_sim {L : Kem1} (Z : Alt L) (cd U cap np g) (e : Env → Env) (X : Env → Prog (RCmd L) (RAns L) Out) :
    SimK Z Eq (.coin envLaw fun E => ((rprog U cap np false (Borne U) X (rforged (SG.Spent U g)) (e E)).via (fairE Z.enc cd) ([], {})).map Prod.fst)
      (kemProg cd fun E => rprog U cap np false (Borne U) (fun E => tS Z (X E)) (rforged (SG.Spent U g)) (e E)) :=
  .same fun E => by
    have k := fair_sim Z cd (rprog U cap np false (Borne U) (fun _ => X (e E)) (rforged (SG.Spent U g)) (e E))
    rwa [Cast.fixed_like] at k
theorem corruptible_sim {L : Kem1} (Z : Alt L) (cd U cap np) (e : Env → Env) (X : Env → Prog (RCmdA L) (RAnsA L) Out) :
    Sim (fun q q' => q' = tOQ Z q) (bOA Z) Eq (((runE Z.enc cd true (.coin envLaw fun E =>
        ((stopA (X E)).via (rctrlA cap (e E) np false) { U := U }).map fun _ => false) {}).via slotsBy []).map fun _ => ())
      (kemProgA cd (.coin envLaw fun E => ((stopA (tR Z (X E))).via (rctrlA cap (e E) np false) { U := U }).map fun _ => false)) := by
  have k := names_sim Z cd (.coin envLaw fun E => ((stopA (X E)).via (rctrlA cap (e E) np false) { U := U }).map fun _ => false)
  rwa [tA, show (fun E => tA Z (((stopA (X E)).via (rctrlA cap (e E) np false) { U := U }).map fun _ => false)) = _ from funext fun E =>
    stopA_tR Z (X E) ▸ via_like (f' := fun _ => .ret false) (stopA (X E)) (fun _ _ => rfl) { U := U }] at k

section
variable (U : Setup) (cap : Caps) (np : Nat) {k a b n c : Nat}
theorem fixed_reads (g : Nat) {X : Env → Tbl → RC Out} (h : ∀ E, Rd nil nil k fun O => X (envOf O E) O) (w : ∀ O, RWithin (X · O) a b n c) :
    Reads toQ ofA (k + 2 ^ 24 * (n + 1)) fun O => kemProg codec fun E =>
      rprog U cap np false (Borne U) (fun E => conv O (X E O)) (rforged (SG.Spent U g)) (envOf O E) := by
  refine Rd.reads (c := nil) (m := nil) (F := fun O => .coin envLaw fun E => ((rprog U cap np false (Borne U) (X · O) (rforged (SG.Spent U g))
    (envOf O E)).via (fairE (K := K) (encAt O) codec) ([], {})).map Prod.fst) (.coin _ fun E _ => ?_) fun O => ?_
  · have x := (((h E).add (c₁ := fun q => 2 ^ 10 * q.isMsg) (2 ^ 10) (fun _ => Nat.le_add_left ..) fun O => (w O _).2.2.1).via
      (fun s => ctrl_rd (sb := E.sb) U cap s (local_env E) np false) {}).frame (2 ^ 10)
    have y : Rd nil nil _ fun O => rprog U cap np false (Borne U) (X · O) (rforged (SG.Spent U g)) (envOf O E) :=
      x.bind fun r => .ite (.more (forged_rd r.2 (local_env E) _ r.1) (Nat.le_add_left ..)) (.zero _)
    exact .more (((y.add (c₁ := fun q => 2 ^ 8 * q.isOwn) (2 ^ 8) (fun _ => Nat.le_add_left ..) fun O => ((hopFair K codec U cap np false (Borne U) _
      (X · O) _ (SK.onlyH_forged _)).2 _ b n c (w O _).2.1 (w O _).2.2.1 (w O _).2.2.2).2.1).via (fairE_rd (L := K) codec enc_local) _).map _
      fun _ => Nat.le_refl _) (by omega)
  · have k := fixed_sim (L := K) (Cast.alt real (tabled O)) codec U cap np g (envOf O) (X · O)
    rw [show toQ O = tKQ (K := K) (Cast.alt real (tabled O)) from funext fun q => by cases q <;> rfl,
      show ofA O = bKA (K := K) (Cast.alt real (tabled O)) from funext fun q => by cases q <;> rfl]
    simp only [show ∀ B, tS (K := K) (α := Out) (Cast.alt real (tabled O)) B = _ from Cast.tS_eq real (tabled O)] at k
    exact k
theorem corruptible_reads {X : Env → Tbl → RCA Out} (h : ∀ E, Rd (RCmdA.cost nil 0) nil k fun O => X (envOf O E) O) (w : ∀ O, WithinA (X · O) a b n c) :
    Reads toO ofO (k + 2 ^ 24 * n) fun O => kemProgA codec (.coin envLaw fun E =>
      ((stopA (convA O (X (envOf O E) O))).via (rctrlA cap (envOf O E) np false) { U := U }).map fun _ => false) := by
  refine Rd.reads (c := nil) (m := nil) (F := fun O => ((runE (K := K) (encAt O) codec true (.coin envLaw fun E =>
    ((stopA (X (envOf O E) O)).via (rctrlA cap (envOf O E) np false) { U := U }).map fun _ => false) {}).via slotsBy []).map fun _ => ())
    (((runE_rd codec (.coin _ fun E _ => ?_) (boxNE_rd (L := K) codec enc_local) _).via (f := fun _ => slotsBy) (fun _ _ => .zero _) _).map _
      fun _ => Nat.le_refl _) fun O => ?_
  · have x := ((stopA_rd ((h E).add (c₁ := fun q => 2 ^ 10 * q.cost RCmd.isMsg 1) (2 ^ 10) (fun _ => Nat.le_add_left ..) fun O => (w O _).2.2.1)).via
      (ctrlA_rd (sb := E.sb) cap (local_env E) np false) { U := U }).map (m' := nil) (fun _ => false) fun _ => Nat.le_refl _
    refine .more (x.add (2 ^ 8) (fun _ => Nat.le_add_left ..) (n := 510 * n) fun O => ?_) (by omega)
    have y := (hopCountA K U cap np false (fun _ _ => False) _ (fun E => stopA (X E O)) (fun _ _ _ _ => .ret false) (envOf O E) b n
      (fun _ _ _ _ => trivial) (AG.stopA_bud (w O _).2.1) (AG.stopA_bud (w O _).2.2.1)).2.2.1
    rwa [← AG.map_false] at y
  · have k := corruptible_sim (L := K) (Cast.alt real (tabled O)) codec U cap np (envOf O) fun E => X (envOf O E) O
    rw [show toO O = tOQ (K := K) (Cast.alt real (tabled O)) from funext fun q => by cases q <;> rfl,
      show ofO O = bOA (K := K) (Cast.alt real (tabled O)) from funext fun q => by cases q <;> rfl]
    simp only [show ∀ B, tR (K := K) (α := Out) (Cast.alt real (tabled O)) B = _ from Cast.tR_eq real (tabled O)] at k
    exact k
end
theorem _root_.Threshold.Moulin.Perm.Reads.mono {Q A α : Type} {Q' A' : Tbl → Type} {f : ∀ O, Q → Q' O} {g : ∀ O, A' O → A} {u v : Nat}
    {D : ∀ O, Prog (Q' O) (A' O) α} (h : Reads f g u D) (l : u ≤ v) : Reads f g v D := h.imp fun _ a => ⟨a.1.mono l, a.2⟩
theorem cheaper {Q A α : Type} {c c' : Q → Nat} (l : ∀ q, c' q ≤ c q) {T : Prog Q A α} {n : Nat} (h : T.Budget c n) : T.Budget c' n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans (l q) h.1, fun a => (ih a (h.2 a)).mono (by have := l q; omega)⟩
  | coin d k ih => exact fun b e => ih b (h b e)
theorem head_le (c : Cmd XQ) : isHead c ≤ c.isXof := by
  unfold isHead; split
  · exact Nat.le_refl _
  · exact Nat.zero_le _
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} (hC : ∀ e, ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n)
  (m : Nat) {W : Num → Com} {z : Size} {q : Nat}
include hC
theorem reduce_counted {A : Adv XQ} (h0 : A.Budget Cmd.isXof q) (h1 : A.Budget Cmd.isCall z.n) :
    Reads toQ ofA (q + 2 ^ 33 * (z.n + 1)) (reduce code room m W A z).kem :=
  (fixed_reads _ _ _ _ (X := fun E O => routed O (padR code room W (setupOf W) E O A)) (fun _ => routed_rd (padR_rd room hC W _ h0 h1))
    fun O E => (inner_within O (padR_within hC _ E O A h0 (cheaper head_le h0) h1)).1 E).mono (by omega)
theorem reduceA_counted {A : AdvA (Cmd XQ) Forgery} (h0 : A.Budget (·.cost Cmd.isXof 0) q) (h1 : A.Budget (·.cost Cmd.isCall 1) z.n) :
    Reads toO ofO (q + 2 ^ 34 * (z.n + 1)) (reduceA code room m W A z).kem :=
  (corruptible_reads _ _ _ (X := fun E O => routedA O (setupOf W) (padA code room E O W A)) (fun _ => routedA_rd _ (padA_rd room hC W h0 h1))
    fun O E => (inner_withinA O _ (padA_within hC E O A h0 (cheaper (fun c => by cases c; exact head_le _; exact Nat.le_refl _) h0) h1)).1 E).mono (by omega)
end Threshold.Moulin.Ora
