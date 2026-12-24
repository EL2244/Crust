import TCB.Observer
import Witness.Claims.Machine
import Witness.Top.Witness
/-! # `Acts` on x86-64: routines that satisfy a contract and routines with a fault -/
namespace PQ.Claims.X86
open Isa Isa.Core Isa.X86 Isa.Sym

x86_program code "x86_64/controls.S" seen_by observer
ready code

routine good code "pick_good" (pick false).sig
routine goodAny code "pick_good" (pick false 0 false).sig
routine saves code "pick_saves" (pick false).sig
routine spills code "pick_spills" (pick false 8).sig
routine multiplies code "pick_multiplies" (pick false).sig
routine restores code "pick_restores" (pick false 8).sig
routine indexesPublic code "pick_indexes" (pick false (pub := true)).sig
def path (taken : Bool) : Job :=
  { (pick false (pub := true)).sig.job 0 ((code.labels.lookup "pick_branches").getD 0) with path := [taken] }
segment even code (path true) until ret
segment odd code (path false) until ret

theorem good.acts : Acts code "pick_good" (pick false) := picks good by fun x => (picked_eq x).1
theorem goodAny.acts : Acts code "pick_good" (pick false 0 false) := picks goodAny by fun x => (picked_eq x).1
theorem saves.acts : Acts code "pick_saves" (pick false) := picks saves by fun x => (picked_eq x).1
theorem spills.acts : Acts code "pick_spills" (pick false 8) := picks spills by fun x => (picked_eq x).1
theorem multiplies.acts : Acts code "pick_multiplies" (pick false) := picks multiplies by fun x => (picked_eq x).1
theorem restores.acts : Acts code "pick_restores" (pick false 8) := picks restores by fun x => (picked_eq x).1

/-- The branch and the index are accepted when `k` is public or may be shown. -/
theorem branches_public : Acts code "pick_branches" (pick false (pub := true)) :=
  either (along even.ok rfl (by decide +kernel) (by kernel_rfl) (by decide +kernel) fun x h => by evaluate even h)
    (along odd.ok rfl (by decide +kernel) (by kernel_rfl) (by decide +kernel) fun x h => by evaluate odd h)
theorem indexes_public : Acts code "pick_indexes" (pick false (pub := true)) :=
  Means.acts (indexesPublic.routine (F := noCalls) fun x _ => by
    suffices h : indexesPublic.fn.Pre noCalls x ∧ indexesPublic.fn.eval noCalls x = [picked x] from ⟨h.1, h.2 ▸ picked_post x⟩
    rcases Nat.mod_two_eq_zero_or_one (x.getD 2 0).toNat with h | h <;> evaluate indexesPublic h)
theorem branches_shown : Acts code "pick_branches" (showing false) := shown branches_public
theorem indexes_shown : Acts code "pick_indexes" (showing false) := shown indexes_public

theorem branches : ¬Acts code "pick_branches" (pick false) := leaks [5, 7, 0] [5, 7, 1] (by decide +kernel)
theorem indexes : ¬Acts code "pick_indexes" (pick false) := leaks [5, 7, 0] [5, 7, 1] (by decide +kernel)
theorem loads : ¬Acts code "pick_loads" (pick false) := leaks [5, 7, 0] [6, 7, 0] (by decide +kernel)
theorem loads_shown : ¬Acts code "pick_loads" (showing false) := leaks [5, 7, 0] [6, 7, 0] (by decide +kernel)
theorem extracts : ¬Acts code "pick_extracts" (pick false) := leaks [5, 7, 0] [5, 7, 1] (by decide +kernel)
theorem multiplies_any : ¬Acts code "pick_multiplies" (pick false 0 false) := leaks [5, 7, 0] [6, 7, 0] (by decide +kernel)
theorem unguarded : ¬Acts code "pick_unguarded" (pick false 8) := leaks [5, 7, 0] [6, 7, 0] (by decide +kernel)
theorem overruns : ¬Acts code "pick_overruns" (pick false) := strays [5, 7, 0] (by decide +kernel)
theorem overreads : ¬Acts code "pick_overreads" (pick false) := strays [5, 7, 0] (by decide +kernel)
theorem defaces : ¬Acts code "pick_defaces" (pick false) := strays [5, 7, 0] (by decide +kernel)
theorem spills_without : ¬Acts code "pick_spills" (pick false) := strays [5, 7, 0] (by decide +kernel)
theorem smears : ¬Acts code "pick_smears" (pick false) := overwrites [5, 7, 0] 8 (by decide +kernel)
theorem forgets : ¬Acts code "pick_forgets" (pick false) := clobbers [5, 7, 0] 3 (by decide +kernel)
theorem rounds : ¬Acts code "pick_rounds" (pick false 8) := clobbers [5, 7, 0] Loc.mxcsr (by decide +kernel)
theorem restores_any : ¬Acts code "pick_restores" (pick false 8 false) := clobbers [5, 7, 0] Loc.mxcsr (by decide +kernel)
theorem slips : ¬Acts code "pick_slips" (pick false 8) := clobbers [5, 7, 0] Isa.rsp (by decide +kernel)
theorem wanders : ¬Acts code "pick_wanders" (pick false) := lost [5, 7, 0] (by decide +kernel)
theorem hangs : ¬Acts code "pick_hangs" (pick false) := lost [5, 7, 0] (by decide +kernel)
theorem traps : ¬Acts code "pick_traps" (pick false 16) := lost [5, 7, 0] (by decide +kernel)
theorem swaps : ¬Acts code "pick_swaps" (pick false) := errs 5 7 0 (by decide +kernel)
theorem idles : ¬Acts code "pick_idles" (pick false) := errs 5 7 0 (by decide +kernel)

routine follows code "follow_good" (follow false).sig

theorem follows.acts : Acts code "follow_good" (follow false) :=
  Means.acts (follows.routine (F := noCalls) fun x _ => ⟨pre_of_plain (by decide +kernel) _ _, by
    rw [show follows.fn.eval noCalls x = [x.getD 0 0] by kernel_rfl]; rfl⟩)
theorem early : ¬Acts code "follow_early" (follow false) := strays [5] (by decide +kernel)
theorem twice : ¬Acts code "follow_twice" (follow false) := leaks [5] [6] (by decide +kernel)
theorem short : ¬Acts code "follow_short" (follow false) := misses 5 (by decide +kernel)

/-! ## Signatures under which `Acts` says too little, and which `Build.Has` refuses -/

theorem good.has {text} : Build.Has ⟨false, [code], text⟩ "pick_good" (pick false) :=
  ⟨rfl, by decide, code, .head _, Sig.callable _ (by decide +kernel), good.acts⟩

/-- A buffer larger than the address space. -/
def vast : Meaning := { sig := { a64 := false, params := [.buffer (2 ^ 64 + 1) 1 [] [] [] false] }, pre _ := True, post _ _ := False }

theorem vast.unplaced {env p e β} (L : Layout env p (vast.sig.contract p.data.length e) β) : False := by
  have := L.nowrap ⟨p.data.length + 1, 0, 2 ^ 64 + 1, false⟩ (List.mem_append_right _ (.tail _ (.head _)))
  dsimp only at this; omega

theorem vast.acts : Acts code "pick_hangs" vast :=
  ⟨(code.labels.lookup "pick_hangs").getD 0, by decide +kernel, fun _ _ => ⟨fun _ _ _ => [], fun _ _ _ _ L => (unplaced L).elim⟩⟩

theorem vast.refused {B : Build} {f} : ¬B.Has f vast := fun ⟨_, _, _, _, c, e, l, _⟩ => let ⟨_, _, _, L, _⟩ := c e l; unplaced L

/-- A result that lies outside its buffer. -/
def beyond (v : Bytes) : Meaning :=
  { sig := { a64 := false, params := [.buffer 8 1 [] [(8, 16)] [] false] }, pre _ := True, post _ o := o[0]! = v }

def idle : Sig := { a64 := false, params := [.buffer 8 1 [] [] [(0, 0)] false] }
routine idles0 code "pick_idles" idle

theorem beyond.acts (w : W) : Acts code "pick_idles" (beyond (bytesOf [w] 8)) := by
  obtain ⟨e, f, l, -, h⟩ := idles0.routine (F := noCalls) (P := fun _ => True) (R := fun _ _ => True) fun _ _ =>
    ⟨pre_of_plain (by decide +kernel) _ _, trivial⟩
  refine ⟨e, l, fun env ld => ?_⟩
  obtain ⟨T, h⟩ := meets_iff.2 (h env ld)
  refine ⟨fun β _ _ => T β [], fun β x s u L _ pre _ => ?_⟩
  obtain ⟨s', run, post, safe⟩ := h β x s u ⟨L.1, L.2, L.3, L.4⟩ ⟨pre.1, pre.2, pre.3⟩ trivial
  refine ⟨s', [w], run, ⟨post.1, fun q m => ?_, fun r n => post.3 r fun v m => n v (.tail _ m),
    fun a => (post.4 a).imp_right fun ⟨r, m, w, o, has, e, v, n⟩ => ⟨r, m, w, o, has, e, v, .tail _ n⟩⟩, rfl, safe⟩
  rcases List.mem_cons.1 m with rfl | m
  · refine ⟨w, rfl, fun r m j _ has => ?_⟩
    have := (by decide +kernel : ∀ r ∈ (idle.contract code.data.length 0).all code, r.hi ≤ 8) r m
    have := has.2.2; omega
  · have := (by decide +kernel : ∀ q ∈ idle.rest code.data.length, ¬(q.2 matches .out _)) q m
    have k := post.2 q m
    obtain ⟨_ | _, v⟩ := q <;> cases v <;> first | exact k | cases this rfl

theorem beyond.refused {B : Build} {f v} : ¬B.Has f (beyond v) := fun h => nomatch h.2.1

end PQ.Claims.X86
