import HostLayer.CachedHostLaws
/-! The games' Sync is boot and adopt of the core; a host that plans by its cached flags (N3) is lawful. -/
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
section
variable {N : Type} {nid : N → Doc W} {hit : (Acct → PK W) → Blk W → N → Bool} {k : Acct → PK W} {J}
/-- the n newest blocks under their true headers, oldest first -/
def offG : List (Blk W) → Nat → List (Offer (sysG N nid hit))
  | b :: ch, n + 1 => offG ch n ++ [(⟨idOf (b :: ch), idOf ch, .nil, 0⟩, fun _ : List (Blk W) => some b)] | _, _ => []
theorem tipG {d : Dk o P Hs nid hit} (h : InvG J k d) : d.v.tip = idOf d.v.chain := by
  rw [View.tip, ← Array.getLast?_toList, h.1]; cases d.v.chain with | nil => rfl | cons => simp [idsOf]
theorem sync_takes (j : Keeps J) {d : Dk o P Hs nid hit} (h : InvG J k d) : ∀ ch, ∃ f n, (offG ch n).foldlM (View.take k) (d.v.cut f) = some (d.sync k ch).v
  | [] => ⟨0, 0, by rw [Dk.sync, (cut_v d 0).1]; rfl⟩
  | b :: ch => by
    rw [Dk.sync]; split
    · exact ⟨_, 0, by rw [(cut_v d _).1]; rfl⟩
    · obtain ⟨f, n, e⟩ := sync_takes j h ch; have i := h.sync j ch
      exact ⟨f, n + 1, by rw [offG, foldlM_append, e]; simp [View.take, tipG i.1, i.2]⟩
theorem sync_adopt (j : Keeps J) {d : Dk o P Hs nid hit} (h : InvG J k d) (tg : d.v.tag = .nil) (ch got) :
    ∃ f n t, (boot k (some d.v)).adopt f (offG ch n) got = some t ∧ t.v = (d.sync k ch).v := by
  obtain ⟨f, n, e⟩ := sync_takes j h ch; obtain ⟨a, b, -⟩ := boot_eq (S := sysG N nid hit) k (some d.v)
  have b : (boot k (some d.v)).v = d.v := by rw [b]; simp [Option.filter_some, tg]
  cases g : (boot k (some d.v)).adopt f (offG ch n) got with
  | none => simp only [St.adopt, a, b, e] at g; cases g
  | some t => have := (adopt_eq g).2.1; rw [a, b, e] at this; exact ⟨f, n, t, g, (Option.some.inj this).symm⟩
end
/-- an input is flagged spent on the disk -/
def flagged (d : D1 o P Hs) (q : Req (Note W) W) : Bool := d.v.box.any fun e => e.dead ≠ 0 && q.ins.contains e.x
variable (o P Hs) in
def s3 : Cached (coreS o P Hs (fun _ => 0) (arch o P Hs)) :=
  { s1 o P Hs with part := fun k (d : D1 o P Hs) ch q co => if flagged (d.sync k ch) q then none else (s1 o P Hs).part k d ch q co }
theorem draft_live {l ks x q z y} (h : draft o P l ks x q z = some y) : ∀ i ∈ q.ins, l ((ks i.1).mkk o P i.2) = true := by
  obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h; have h := (Option.ite_none_right_eq_some.1 h).1
  simp only [Bool.and_eq_true, all_eq_true] at h; exact h.1.1.1.1.2
theorem lawInv (ok : P.Ok) : (s3 o P Hs).Law true (InvG J1) :=
  have L : (s1 o P Hs).Law true (InvG J1) := lawG ok wideS keeps1 acc1_ok
  ⟨L.unit, L.bare, L.inv0, L.accept, L.acceptAny, fun {k d ch s} q co i v => by
      by_cases f : flagged (Dk.sync k d ch) q = true
      · rw [show (s3 o P Hs).part k d ch q co = none from if_pos f]
        refine ⟨Eq.symm (Option.map_eq_none_iff.2 (Option.map_eq_none_iff.2 (Option.bind_eq_none_iff.2 fun y e => ?_))), nofun⟩
        obtain ⟨x, m, u⟩ := any_eq_true.1 f; simp only [Bool.and_eq_true, decide_eq_true_eq, contains_iff_mem] at u
        have i' := InvG.sync keeps1 i ch; have l := draft_live e _ u.2
        replace l := ((valid_tidy ok (alt_valid (a := altS o P Hs) v)).1.live (Hs := Hs) (k x.x.1) x.x.2).symm.trans l
        refine absurd ((i'.1.2 x m).1.1.trans (first_zero.2 fun b mb => ?_)) u.1
        rw [i'.2] at mb; simpa [hit1] using all_eq_true.1 l (b, []) (mem_map_of_mem mb)
      · rw [show (s3 o P Hs).part k d ch q co = _ from if_neg f]; exact L.part q co i v, L.prove, L.ask, L.absorb⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.sync_adopt
#print axioms LedgerRules.HostCore.lawInv
