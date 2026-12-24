import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Fidelity.ModJointB
import Aggregate.Circuit.Proof.Fidelity.ModPinnedSystem
import Aggregate.Circuit.Proof.Fidelity.PinnedHosts
import Aggregate.Circuit.Proof.Fidelity.TreeFollows
import Aggregate.Outer.Proof.Compiled.Top
open Aggregate.Iop.Fidelity Aggregate.Iop.Mod.Compiled Aggregate.Iop.Mod.Scheme Aggregate.Iop.Mod.Systems

open Classical Finset
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Placement Aggregate.Iop.Compile
open Aggregate.Iop.Fidelity.Shown (System sorts)
open Aggregate.Iop.Fidelity.Pinned (Rest Vars gives_verify whole_gives vk_var place_eq)
open Aggregate.Iop.Fidelity.PinsTie (Row)
open Aggregate.Iop.Mod.Compiled (own pinOf kindOf)
open Aggregate.Iop.Mod.Scheme (Fixed sysOf)

namespace Aggregate.Iop.Mod.Fidelity.End

open Aggregate.Iop.Fields (K E4)

def ByteOk (b : Cls) : Prop :=
  match Scheme.table.lookup b.val, All.circuitOf b.val with
  | some t, some y => b.val ∈ bytes ∧ y.S.mu = (pinOf Compiled.own b).MU ∧ y.S.m = (pinOf Compiled.own b).M ∧
      y.k = t.2.2 ∧ y.c.n = t.2.1 ∧ y.height = t.1 - t.2.1
  | some _, none => False
  | none, _ => True

instance (b : Cls) : Decidable (ByteOk b) := by unfold ByteOk; split <;> infer_instance

theorem bytes_ok : ∀ x ∈ Scheme.table, ByteOk (Fin.ofNat 256 x.1) := by decide +kernel

theorem pin_of {r : Systems.System} (hr : r ∈ Systems.systems) {b : Cls} (hb : r.pin.byte = b.val) :
    pinOf Compiled.own b = r.pin := by
  obtain ⟨b', e, -, hp⟩ := lookup_all.2.2 Compiled.own (by simp) (r.pin, r.kind) (List.mem_map_of_mem hr)
  obtain rfl : b' = b := Fin.ext (e.trans hb)
  exact hp

theorem made_gives (nm y x r L) (a b c : List (Fidelity.Lc Q)) : Pinned.Gives ((made nm y x r L).verify a b c)
    fun o => Vars ops (16 * (10272 / 16)) o.rest.1.clear := by
  unfold made
  dsimp only
  unfold All.verify
  exact gives_verify ops (salt ops) (All.top y.c y.S) (All.parts ops Q.limb y.c) [] a b c

theorem ran_clear (nm y x r L) (σ : ℕ → K) (o : Left Q Rest) :
    ((made nm y x r L).ran limbs σ o).clear = o.rest.1.clear.map (vk σ) := rfl

theorem byte_of {b : Cls} {t : ℕ × ℕ × ℕ} (ht : Scheme.table.lookup b.val = some t) :
    ∃ y, All.circuitOf b.val = some y ∧ b.val ∈ bytes ∧ y.S.mu = (pinOf Compiled.own b).MU ∧
      y.S.m = (pinOf Compiled.own b).M ∧ y.k = t.2.2 ∧ y.c.n = t.2.1 ∧ y.height = t.1 - t.2.1 := by
  have bo : ByteOk b := by
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 ht
    have := bytes_ok (b.val, t) (by rw [e]; simp)
    rwa [Fin.ofNat_val_eq_self] at this
  unfold ByteOk at bo
  rw [ht] at bo
  revert bo
  cases hy : All.circuitOf b.val with
  | none => exact False.elim
  | some y => exact fun h => ⟨y, rfl, h⟩

theorem place_at {o : Option (Shown.System Rest)} {y : Shown.System Rest} (ho : o = some y) {c : ℕ} {l}
    (hl : y.whole.1.1[c]? = some l) {a u : ℕ} (f : ℕ → ℕ)
    (hu : l.left.rest.1.clear.getD a [] = Fidelity.var ops u) :
    (o.bind fun y => y.whole.1.1[c]?.map fun l =>
      f (((l.left.rest.1.clear.getD a []).head?.map Prod.fst).getD 0)).getD 0 = f u := by
  rw [ho, Option.bind_some, hl, Option.map_some, Option.getD_some, hu]
  rfl

theorem asg_at {Nw : ℕ} (F F' : Fixed Nw) (b : Cls) (P : Tie.Cert) (s : Sh Q) (W : ℕ → K) (u : ℕ) :
    asg (Scheme.sysOf F b []) (placement P s) W u =
      W ((pinOf Compiled.own b).ly.phys (addrOf (layOf (Scheme.sysOf F' b [])) P u)) := rfl

theorem hosts : Last.HostsStmt := by
  intro Nw F₀ file P sol b hP hb
  obtain ⟨tb, htb⟩ := Option.ne_none_iff_exists'.1 hb
  obtain ⟨y, hy, hm, hmu, hmm, hk, hn, hh⟩ := byte_of htb
  obtain ⟨y', x, r, L, h⟩ := has_of (names F₀) hP hm
  obtain rfl : y = y' := by simpa [hy] using h.circuit
  have hr := List.mem_of_find?_eq_some h.pin.1
  have pin : pinOf Compiled.own b = r.pin := pin_of hr (by simpa using List.find?_some h.pin.1)
  have sys : ∀ st, Scheme.sysOf (fixed F₀ file P sol) b st = r.pin.sys ((Compiled.kindOf Compiled.own b).elim 0 Kind.gm) (mats L)
      (st.map fun w => Fields.word w.val) := fun st => by
    show (pinOf Compiled.own b).sys _ ((Tie.read (file b.val)).elim (F₀.Ms b) mats) _ = _
    rw [pin, h.list]; rfl
  obtain ⟨L', hL, -, t⟩ := tie_sound (hP _ hm).1
  obtain rfl : L' = L := Option.some.inj (hL.symm.trans h.list)
  have t := t r hr (by simpa using List.find?_some h.pin.1) ((Compiled.kindOf Compiled.own b).elim 0 Kind.gm) []
  rw [← h.recording] at t
  have sh : shape b = ⟨tb.1, tb.2.1⟩ := by unfold shape; rw [htb]; rfl
  have lv : innerCount b = tb.2.2 := by unfold innerCount; rw [htb]; rfl
  refine ⟨_, h.system, ?_, t.2, ?_, ?_, ?_, ?_⟩
  · rw [sys]; exact t.1
  · show List.ofFn (names F₀ b.val) = inK (List.ofFn (F₀.key b))
    rw [inK, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => by
      simp only [names, Fin.ofNat_val_eq_self, Function.comp])
  · refine ⟨hmu, hmm, ?_, ?_, ?_⟩
    · show y.k = _; rw [lv, hk]
    · show y.c.n = _; rw [sh, hn]
    · show y.height = _; rw [sh, hh]
  · intro Pt
    rw [sys]
    have := h.sum ((Compiled.kindOf Compiled.own b).elim 0 Kind.gm) [] Pt
    rw [← h.pin.2.1, ← h.pin.2.2] at this
    exact this
  · intro W c l hl a ha
    have v := whole_gives _ (made_gives _ _ _ _ _) l (List.mem_of_getElem? hl)
    have lt : a < l.left.rest.1.clear.length := ha.trans_eq (show 10272 = _ from v.1.symm)
    obtain ⟨u, hu⟩ := v.2 _ (List.getElem_mem lt)
    have e : (fixed F₀ file P sol).clear b c a =
        (pinOf Compiled.own b).ly.phys (addrOf (layOf (Scheme.sysOf F₀ b [])) (P b.val) u) :=
      place_at h.system hl (fun v => (pinOf Compiled.own b).ly.phys (addrOf (layOf (Scheme.sysOf F₀ b [])) (P b.val) v))
        ((List.getD_eq_getElem _ _ lt).trans hu)
    rw [e, ran_clear, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, hu, Pinned.vk_var]
    exact asg_at _ _ _ _ _ _ _

end Aggregate.Iop.Mod.Fidelity.End
