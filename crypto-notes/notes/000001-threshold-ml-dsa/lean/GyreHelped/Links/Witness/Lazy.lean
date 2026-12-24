import GyreHelped.Links.Proof.Lazy.Counts
import GyreHelped.Links.Proof.Lazy.Seeds
/-! # The reads of seeds and the list of names are needed

A step 2 reads a pair of seeds, so the count of `Lazy.Seeds` is attained, what the party then holds is the seed that was read, and a
client tells drawn seeds from zero. A search of a list that lacks a named run misses it, and one signal puts a run on the list. -/
noncomputable section
namespace GyreHelped.Links.Lazy.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {N : Net} {κ : Capsule Key} {S : ℕ}

/-- A client with one step 2 has one pair of seeds read. -/
theorem one_read (r : N.R) (a : N.P) (fresh : N.P → κ.EK) (cts : N.P → κ.CT) (pub : N.Pair S → κ.EK) :
    let B : N.Client κ := fun _ => (fun _ => True) <$> call (R := Net.Ask.Reply) (.second r a fresh cts)
    (∀ e, (B e).Calls Net.Ask.opens 1) ∧ ¬ (seeded S B pub).Calls Sum.isRight 0 :=
  ⟨fun _ => (Prog.Calls.call_one _).map, fun h => absurd h.1 (Nat.not_succ_le_zero 0)⟩
/-- After step 2 a party's lasting key with itself is the first seed of its pair. -/
theorem holds_seed (pub : N.Pair S → κ.EK) (own : N.R → N.P → Key × Key) (r : N.R) (a : N.P) (fresh cts) (b : N.Ends κ) (l : List N.R)
    {sent σ} (hb : b r a = .first sent) (hσ : N.slot S l r = some σ) :
    Leaves (fun y => ∃ k c f s, y.2.1 r a = .second k c f s ∧ k a = (own r a).1) (Net.real pub own (.second r a fresh cts) (b, l)) := by
  simp only [Net.real, hb, hσ]
  exact leaves_bind_all _ fun y => leaves_pure _ ⟨_, _, _, _, by simp only [Net.Ends.put, update_self]; rfl, update_self ..⟩
/-- With no peer, step 2 draws and calls nothing, and other seeds leave the party in another state, so the read is needed. -/
theorem seed_needed (pub : N.Pair S → κ.EK) {own own' : N.R → N.P → Key × Key} (r : N.R) (a : N.P) (fresh cts) (b : N.Ends κ)
    (l : List N.R) {sent σ} (hb : b r a = .first sent) (hσ : N.slot S l r = some σ) (alone : N.members.erase a = ∅)
    (ne : (own r a).1 ≠ (own' r a).1) :
    ∃ y y', Net.real pub own (.second r a fresh cts) (b, l) = pure y ∧ Net.real pub own' (.second r a fresh cts) (b, l) = pure y' ∧
      y.2 ≠ y'.2 := by
  have none' {β : Type} (f : N.P → Net.Code N κ S β) : Net.peers a f = pure fun _ => none := by
    simp only [Net.peers, alone, notMem_empty, if_false, eachOf, each_pure]; rfl
  simp only [Net.real, hb, hσ, none', pure_bind]
  refine ⟨_, _, rfl, rfl, fun e => ne ?_⟩
  have e := congrFun (congrFun (congrArg Prod.fst e) r) a
  simp only [Net.Ends.put, update_self, Net.End.second.injEq] at e
  simpa only [update_self] using congrFun e.1 a

/-- A party makes its three steps, asks for a MAC under its lasting key with itself, and compares it with the oracle at the key zero. -/
def peek (r : N.R) (a : N.P) (keys : N.P → κ.EK) (cts : N.P → κ.CT) (z : N.Z) : N.Client κ := fun _ => do
  let _ ← call (R := Net.Ask.Reply) (.first r a keys)
  let _ ← call (R := Net.Ask.Reply) (.second r a keys cts)
  let _ ← call (R := Net.Ask.Reply) (.third r a cts 0)
  let τ : Key ← call (R := Net.Ask.Reply) (.tag r a a z)
  let τ' : Key ← call (R := Net.Ask.Reply) (.raw (.tag 0 a a z))
  pure (τ = τ')
theorem peek_run (pub : N.Pair (S + 1) → κ.EK) (own : N.R → N.P → Key × Key) (r : N.R) {a : N.P} (keys cts) {z : N.Z}
    (ha : a ∈ N.honest) (alone : N.members = {a}) (hz : N.lasting (.inr z) = true) (e) :
    Prod.fst <$> (peek r a keys cts z e).serve (Net.real pub own) (fun _ _ => .idle, []) =
      Net.oracle (.tag (own r a).1 a a z) >>= fun τ : Key => (fun τ' : Key => τ = τ') <$> Net.oracle (.tag 0 a a z) := by
  have none' {β : Type} (f : N.P → Net.Code N κ (S + 1) β) : Net.peers a f = pure fun _ => none := by
    simp only [Net.peers, alone, erase_singleton, notMem_empty, if_false, eachOf, each_pure]; rfl
  have hσ : N.slot (S + 1) [r] r = some 0 := by simp [Net.slot]
  simp only [peek, serve_seq, serve_call, Net.real, Net.enter, List.not_mem_nil, if_false, List.nil_append, hσ, if_pos ha, none',
    pure_bind, Net.Ends.put, update_self, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, if_true, Net.Ends.key, alone,
    mem_singleton, hz, Option.elim_some, bind_map_left, serve_map, _root_.map_bind, map_pure, bind_pure_comp, Functor.map_map]
/-- **A client sees the seeds.** For a party with no peer, the links with both seeds taken as zero do not have the distribution of
the links with seeds drawn on demand. -/
theorem seed_seen (pub : N.Pair (S + 1) → κ.EK) (r : N.R) {a : N.P} (keys cts) {z : N.Z} (ha : a ∈ N.honest)
    (alone : N.members = {a}) (hz : N.lasting (.inr z) = true) :
    ¬ (aside Net.Raw.law (Prod.fst <$> (peek r a keys cts z fun b => pub (none, b)).serve (Net.real pub 0) (fun _ _ => .idle, []))).Same
      (onKem (S + 1) (peek r a keys cts z) pub) := by
  intro e
  replace e := e.trans (sameSeeds N κ _ (S + 1) pub)
  let h : (x : Kem.Ask κ (N.Pair (S + 1)) (N.Link (S + 1))) → Unit → PMF (x.Reply × Unit)
    | .link _, _ => PMF.pure ((cts a, 0), ())
    | .open .., _ => PMF.pure (0, ())
  have law := e Unit h ()
  simp only [Net.onKem, peek_run pub _ r keys cts ha alone hz] at law
  have one : (1 : Key) ≠ 0 := one_ne_zero
  have mem : (False, ()) ∈ (lawWith h (sample (unif (N.R → N.P → Key × Key)) >>= fun own => aside Net.Raw.law
      (Net.oracle (.tag (own r a).1 a a z) >>= fun τ : Key => (fun τ' : Key => τ = τ') <$> Net.oracle (.tag 0 a a z))) ()).support := by
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨fun _ _ => (1, 0), PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(1 : Key), PMF.mem_support_uniformOfFintype _, ?_⟩
    have ne : (Net.Raw.tag 0 a a z : N.Raw κ) ≠ .tag 1 a a z := fun e => one (Net.Raw.tag.inj e).1.symm
    simp only [Net.oracle, call, Prog.map_eq, Prog.bind, Prog.serve, keeps, comp_apply, update_of_ne ne]
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(0 : Key), PMF.mem_support_uniformOfFintype _, ?_⟩
    show _ ∈ (PMF.pure ((1 : Key) = 0, ())).support
    simp [one]
  rw [← law] at mem
  obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
  simp only [Net.oracle, call, Prog.map_eq, Prog.bind, Prog.serve, keeps, Pi.zero_apply, Prod.fst_zero, comp_apply, update_self] at hv
  have : (False, ()) ∈ (PMF.pure (v = v, ())).support := hv
  simp at this

variable {p : Setup} {L : Layer.LockField}
/-- A search of the empty list misses a run whose key has a name, and the list after the signal that names it finds it. -/
theorem list_needed (j : Fin p.M) (hj : j ∈ p.first) (r : Run p) (kid : Digest) (V : List (Input 1)) :
    let x : Signal p L := .kid j r kid V
    let c := (Core.empty : Core p).after x
    c.runOf kid = some r ∧ runIn [] c kid = none ∧ runIn (named [] x) c kid = some r ∧ (named [] x).length = 1 := by
  intro x c
  have hc : c.kids = update (fun _ => none) r (some (kid, V)) := by simp only [c, x, Core.after, Core.empty, hj, and_self, if_true]
  have one : runIn (named [] x) c kid = some r := by simp [runIn, named, x, hc]
  refine ⟨?_, rfl, one, rfl⟩
  rw [← (Holds.after (l := []) (c := Core.empty) (fun _ e => (e rfl).elim) x).runIn]
  exact one
end GyreHelped.Links.Lazy.Witness
