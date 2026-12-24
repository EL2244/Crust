import PrunedLedger.RepeatedOutputs
import PrunedLedger.ChainSupply
import PrunedLedger.LinkedHonestLocality
/-! Forgery events and ledger results on derived chains over free anchors. -/
/-! Forgeries read from the steps -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat)
/-- no slot of the steps with a pair of A that is not lost has a signature on a listed msg, or a token, that no run gave -/
def Unforged (D : List Call) (f : File) (ds : List Step) (runs : List Press) (lost : Nat × Nat → Prop) (A : Roster) : Prop :=
  ∀ s ∈ slotsOf ds, (s.vk, s.tk) ∈ A.pairs → ¬ lost (s.vk, s.tk) → if f = .Eo then
    ∀ u o t, .dr u o t ∈ ds.flatMap (·.takes) → ∀ v ∈ [s.sig, t], G.ver (s.ot H) u v = true →
      ∃ R ∈ runs, R.key.2 = s.tk ∧ R.eff.s H R.m = u
  else ∀ a, (.msg, a) ∈ D → S.ver s.vk (H .msg a) s.sig = true → ∃ R ∈ runs, R.key.1 = s.vk ∧ R.gives T H = (false, H .msg a)
def DChain.Honest (d : DChain) (runs : List Press) (os : List OwnNamed) : Prop :=
  d.Ok T H S G dc ∧ (∀ R ∈ runs, R.Ok T H) ∧ ∀ o ∈ os, o.1.Of H (o.2.1.avk H) o.2.2
/-- A is safe for the row of block h, and the stamps of h hold no forgery -/
def DChain.Fine (d : DChain) (runs : List Press) (lost : Row → Nat × Nat → Prop) (A : Roster) (h : Nat) : Prop :=
  A.Safe (lost (T.row h)) ∧ ∀ s ∈ d.st, s.h = h →
    Unforged T H S G (d.calls T H dc) (T.row h).file s.ds runs (lost (T.row h)) A
/-- the calls of steps and validators, and those of the witnesses read from the steps -/
def DChain.all (d : DChain) : List Call := d.calls T H dc ++ M.calls T H (d.wit T H)
end PrunedLedger.M
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {dc : Nat} {d : DChain} {D : List Call}
theorem DChain.honest (hT : T.Ok) (C : Clean H (d.calls T H dc)) {runs os} (h : d.Honest T H S G dc runs os)
    (fs) : ∃ ev, LinkedOwners.Honest T H S G (d.wit T H) ev runs os ∧ (∀ lost (o : OwnNamed), ∀ x ∈ forms (d.wit T H), x.2.eff.n ≠ 0 →
      d.Fine T H S G dc runs lost o.2.1 x.1 → LinkedOwners.Fine T H S G ev runs lost o x) ∧ LinkedOwners.honCalls T H (d.wit T H) ev runs os fs ⊆
      d.all T H dc ++ runs.flatMap (·.calls T H) ++ os.flatMap (·.calls H fs) := by
  have : ∀ x : Nat × WForm, ∃ e, x ∈ forms (d.wit T H) → x.2.eff.n ≠ 0 → LinkedOwners.Files T H S G x.2.eff e ∧
      LinkedOwners.evCalls T H x.2.eff e ⊆ d.calls T H dc ∧ ∀ lost A, d.Fine T H S G dc runs lost A x.1 →
        LinkedOwners.NoForg T H S G runs (lost (T.row x.1)) A x.2.eff e := fun x => by
    by_cases q : x ∈ forms (d.wit T H) ∧ x.2.eff.n ≠ 0
    swap; · exact ⟨⟨default, 0, [], 0⟩, fun a b => absurd ⟨a, b⟩ q⟩
    rcases h.1.2.2.2 _ (d.wit_pub ▸ mem_pub q.1) with ⟨κ, -, -, e⟩ | ⟨p, s, ms, e, my⟩
    · exact absurd (congrArg (·.eff.n) e) q.2
    have b := s.backed C (h.1.2.2.1 s ms) (d.sc (fun _ a => a) ms) my
    have r : T.rowOf x.2.eff = T.row x.1 := (hT.n7 p.2.2.2.1).2
    have br : x.2.eff.br = (T.row x.1).br := p.2.2.2.1
    dsimp only at e; rw [Backed, e] at b
    simp only [LinkedOwners.Files, LinkedOwners.evCalls, LinkedOwners.NoForg, Files, evCalls, NoForg, Table.parOf, r, br]
    by_cases f : (T.row x.1).file = .Eo <;> simp only [File.reads, f, if_true, if_false] at b ⊢
    · obtain ⟨v, -, b1, b2, b3, b4⟩ := b
      refine ⟨⟨default, v⟩, fun _ _ => ⟨b1, b2, ?_⟩⟩
      rintro lost A ⟨-, u⟩ j hj _ a nl ⟨z, mz, rfl, t, mt, w⟩
      have u := u s ms e z (b3 j hj mz) a nl
      rw [if_pos f] at u; exact u _ _ _ b4 t mt w
    · obtain ⟨v, b1, b2, b3⟩ := b
      refine ⟨⟨v, 0, [], 0⟩, fun _ _ => ⟨b1, b2, ?_⟩⟩
      rintro lost A ⟨-, u⟩ _ a nl j i l ⟨hi, z, mz, rfl, -, -, -, w⟩
      have u := u s ms e z (b3 i hi (List.mem_of_getElem? mz)) a nl
      rw [if_neg f] at u w
      refine u _ (b2 (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_right _ ?_⟩))) w
      rw [if_neg f]; exact .head _
  choose ev g using this
  refine ⟨ev, ⟨d.wd hT C h.1 fun _ a => a, fun x m n => (g x m n).1, h.2⟩, fun lost o x m n u => ⟨u.1, (g x m n).2.2 _ _ u⟩, ?_⟩
  · refine List.append_subset.2 ⟨List.subset_append_of_subset_left _ (List.append_subset.2 ⟨List.subset_append_of_subset_left _
      (List.append_subset.2 ⟨List.subset_append_right .., List.subset_append_of_subset_left _ (flat_sub' fun x m => ?_)⟩),
      List.subset_append_right ..⟩), List.subset_append_right ..⟩
    rw [List.mem_filter, decide_eq_true_eq] at m
    exact (g x m.1 m.2).2.1
theorem DChain.n_ne (k : d.Ok T H S G dc) {x w} (m : x ∈ forms d.ch) (s : w ∈ x.2.shows) : x.2.eff.n ≠ 0 := by
  rcases k.2.2.2 x m with ⟨κ, -, -, e⟩ | ⟨p, -⟩
  · rw [e] at s; cases s
  · exact Nat.one_le_iff_ne_zero.1 p.1.1
end PrunedLedger.M
/-! Ledger results on derived chains. -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (hT : T.Ok) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat) (d : DChain)
include hT
theorem derived_honest_eo (d : DChain) (runs os fs) : UpTo H (d.calls T H dc) (d.Honest T H S G dc runs os →
    ∃ ev, LinkedOwners.Honest T H S G (d.wit T H) ev runs os ∧ (∀ lost (o : OwnNamed), ∀ x ∈ forms (d.wit T H), x.2.eff.n ≠ 0 →
      d.Fine T H S G dc runs lost o.2.1 x.1 → LinkedOwners.Fine T H S G ev runs lost o x) ∧ LinkedOwners.honCalls T H (d.wit T H) ev runs os fs ⊆
      d.all T H dc ++ runs.flatMap (·.calls T H) ++ os.flatMap (·.calls H fs)) := upTo_iff.2 fun C h => d.honest hT C h fs
theorem derived_own_nf_shown (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) (d : DChain) (runs : List Press) (lost) (o : OwnNamed) (f) :
    UpTo H (d.all T H dc ++ runs.flatMap (·.calls T H) ++ [o].flatMap (·.calls H [f]))
      (d.Honest T H S G dc runs [o] → ∀ x ∈ forms d.ch, o.1.nf H f ∈ x.2.shows →
        d.Fine T H S G dc runs lost o.2.1 x.1 → ∃ R ∈ runs, R.avk = o.2.1.avk H ∧
        R.eff = x.2.eff ∧ ∃ v, R.Lists { o.1.note H with v := v } ∧ (Leaf d.ch (o.1.cm H) → v = o.1.v)) :=
  upTo_iff.2 fun C h x m w g => by
    obtain ⟨ev, a, b, s⟩ := d.honest hT (C.mono (by intro; simp [DChain.all]; tauto)) h [f]
    have n := d.n_ne h.1 m w
    rw [← d.wit_pub (T := T) (H := H)] at m ⊢
    obtain ⟨y, q, rfl⟩ := of_mem_pub m
    exact lift (C := (LinkedOwners.NfListed T · S G _ ev runs lost o f)) (fun _ i => LinkedOwners.nf_listed hT hl i)
      (fun _ g _ => LinkedOwners.loc_nf_listed hT g) (C.mono s) a y q w (b lost o y q n g)
end PrunedLedger.LedgerResults
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {dc : Nat} {r : Row}
theorem Child.Ok.mono {o : Child} {x y} (k : o.Ok H dc x) (s : x ⊆ y) : o.Ok H dc y := ⟨s k.1, k.2⟩
theorem Step.Ok.mono {x y} (s : x ⊆ y) : ∀ {t : Step}, t.Ok T H S G dc r x → t.Ok T H S G dc r y
  | .pay _ _ _ none, k => k
  | .pay _ _ _ (some _), k => ⟨k.1, k.2.1.mono s, k.2.2⟩
  | .node .., k => ⟨fun z m => ⟨s (k.1 z m).1, (k.1 z m).2⟩, k.2⟩
  | .cache (.read ..), k => k
  | .cache (.bind ..), k => ⟨k.1.mono s, k.2⟩
  | .cache (.update ..), k => ⟨k.1.mono s, k.2.1.mono s, k.2.2⟩
theorem Der.append {b} (hb : Der T H S G dc r b) : ∀ {a}, Der T H S G dc r a → Der T H S G dc r (a ++ b)
  | [], _ => hb
  | _ :: _, h => ⟨h.1.mono (List.map_subset _ (List.subset_append_left ..)), hb.append h.2⟩
end PrunedLedger.M
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (hT : T.Ok) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat)
include hT
theorem derived_covers_apart (d : DChain) (Ns : List (Full Nat)) :
    UpTo H (d.all T H dc ++ Ns.flatMap (·.calls H (epochs T.P (d.wit T H)))) (d.Ok T H S G dc → Covers T.P H d.ch Ns ∧
      ((forms d.ch).flatMap fun x => x.2.shows ++ [x.2.cms]).Nodup ∧ Apart H d.ch) := upTo_iff.2 fun C k =>
  d.wit_pub (T := T) (H := H) ▸ upTo_iff.1 (supply_covers_apart hT H _ Ns) (C.mono (by intro; simp [DChain.all]; tauto))
    (d.wd hT C k (by intro; simp [DChain.all]; tauto))
theorem derived_nf_once (d : DChain) (N N' : Full Nat) (f f') :
    UpTo H (d.all T H dc ++ N.calls H [f, f'] ++ N'.calls H [f']) (d.Ok T H S G dc →
      ((shown T.P d.ch).Pairwise fun a b => ¬ ((a.tg.1 = N.nf H f ∨ a.tg.2 = N.nf H f) ∧
        (b.tg.1 = N.nf H f' ∨ b.tg.2 = N.nf H f'))) ∧ (Leaf d.ch (N.cm H) → Leaf d.ch (N'.cm H) → N.cm H ≠ N'.cm H →
          N.ψ ≠ N'.ψ ∧ N.nf H f ≠ N'.nf H f')) := upTo_iff.2 fun C k =>
  d.wit_pub (T := T) (H := H) ▸ upTo_iff.1 (supply_tags_distinct hT H _ N N' f f') (C.mono (by intro; simp [DChain.all]; tauto))
    (d.wd hT C k (by intro; simp [DChain.all]; tauto))
theorem derived_no_meet (d : DChain) (r ℓ) (Y : WForm) : UpTo H (d.all T H dc ++ formCalls T H (T.par r) d.ch Y ++
    Y.ins.flatMap (·.calls H (epochs T.P (d.wit T H)))) (d.Ok T H S G dc → M.AtAnchor T H r (d.wit T H) ℓ Y →
      (∀ N ∈ Y.ins, Credited T.P H d.ch N) → Unused d.ch Y.eff.id → ∀ x ∈ forms d.ch, ¬ Meets x.2 Y.toForm) :=
  upTo_iff.2 fun C k => d.wit_pub (T := T) (H := H) ▸ upTo_iff.1 (supply_fresh_form hT H r _ ℓ Y)
    (C.mono (by intro; simp [DChain.all, d.wit_pub]; tauto)) (d.wd hT C k (by intro; simp [DChain.all]; tauto))
end PrunedLedger.LedgerResults
