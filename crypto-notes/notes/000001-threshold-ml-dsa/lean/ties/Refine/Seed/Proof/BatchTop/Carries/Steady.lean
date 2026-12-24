import Refine.Seed.Proof.BatchTop.Carries.Wants

/-! # Four passes teach the wrapper all that a round before the replay reads -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Block ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Wrap (ev Plain ev_bind ev_map ev_call ev_ite ev_pure)
open _root_.Refine.Seed.Session (Wide parties present)
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Host Scene Act active nameOf runOf frameOf countedOf
  context view catchUp recorded seedsIn joinsIn keyPair seedOf lift)
open _root_.Seed.Phase.Real (In DCall Peek serveD)
open _root_.Seed.Phase (decoded myKey under)
open _root_.Refine.Seed.Session (unpackF)

variable {st : setup.Setup} {G : Given st} {h : In (frame G).toCore Dig → Dig} {T : Posts} {Nm : Names st}
  {vk : Holder → Vk} {known : List (Part F (τ G))} {m : Member F (τ G)} {t : Trail} {j : F} {b : List ℕ} {y y' y'' : Y G}

/-! ## Parts and slices come from entries -/

theorem part_entry {H : Calls} {π n c k s l x} (e : postOf H st π n c b k s l = some x) :
    ∀ p ∈ x.part, ∃ e ∈ (Log.entriesFrom b 0).getD [], p = Log.within b e.part := by
  unfold postOf at e
  split_ifs at e
  obtain ⟨x0, h0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨ps, hp, h1⟩ := Option.bind_eq_some_iff.1 h0
  obtain ⟨es, he, -⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨P, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
  intro p hx
  have hx : p ∈ P.part.map (Log.within b) := by split_ifs at hx <;> exact hx
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨pre, e, post, rfl, -, ⟨u, hu, -, hu'⟩, -⟩ :=
    ((Log.Proof.marks _ _ _ _ _ _ b es he ps hp).2.1 P (List.mem_of_find?_eq_some h2)).2 r hr
  refine ⟨e, by rw [he]; simp, congrArg _ ?_⟩
  unfold Log.accept at hu
  dsimp only at hu
  split_ifs at hu <;> cases hu <;> cases hu' <;> rfl
theorem view_some {k s l u} {q : Plan F (τ G)} (e : (view q m (inboxAt h T Nm vk known m t j b k)).1 s l = some u) :
    ∃ x, postOf (reading h T known m) st (proc G j) (bare m) (carryOf G vk j) b (ctxDown Nm m (k s)) s l = some x ∧
      u = gotUp h T known m j s l x := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 ha).1
  unfold postAt at hx
  split_ifs at hx
  exact ⟨x, hx, rfl⟩
theorem unpack_ne {p : List ℕ} {w : ℕ} {l : List F} (e : unpackF p w = some l) (hw : 0 < w) : p ≠ [] := by
  rintro rfl
  have := (Session.Proof.unpackF_some e).1
  unfold packedLen at this
  simp only [List.length_nil] at this
  omega
theorem step_of {s l x u} (e : (gotUp h T known m j s l x).1 = u) : u.step = s := by
  rw [← e, Twins.gotUp_fst, Twins.bodyUp_step, Twins.bodyOf_step]

section Shapes
variable {h' : In (frame G).toCore Dig → Dig} (hk : Marked h h') (hp : Parted h h' known m b) (hb : ∀ v ∈ b, v < 256)
  {s : Step} {l : F} {x : Log.Message}
  (hx : ∀ p ∈ x.part, ∃ e ∈ (Log.entriesFrom b 0).getD [], p = Log.within b e.part)
include hk hp hb hx

theorem part_known (hl : m.last = some s) {d p u} (e : gotUp h T known m j s l x = (.deal d, p, u)) :
    h' (.part p) = h (.part p) := by
  obtain rfl : Step.deal = s := step_of (congrArg Prod.fst e)
  have e1 := (Twins.gotUp_fst ..).symm.trans (congrArg Prod.fst e)
  unfold gotUp at e
  dsimp only at e
  rw [if_neg (not_not.2 hl), e1] at e
  obtain rfl := (Prod.mk.inj (Prod.mk.inj e).2).1
  simp only [bodyOf] at e1 ⊢
  split at e1
  swap
  · cases e1
  dsimp only
  rcases k : x.part with _ | p
  · dsimp only [Option.elim]
    split_ifs
    · have : partUp known (committee st \ m.out).card [0] = some (failing G) := by
        simp [partUp, parsed, show ∀ n, ¬ 1 = 1568 + n from fun n => by omega, Nat.add_assoc]
      rw [show ∀ a, partBytes (st := st) a (some ([0], fun _ => none)) = [0] from fun _ => by simp [partBytes], this]
      exact hk.failing
    · exact hk.none
  · obtain ⟨e, he, rfl⟩ := hx p k
    dsimp only [Option.elim]
    rw [show (activeOf st (bare m)).card = (committee st \ m.out).card from rfl,
      Batch.Proof.partBytes_partOf (b := Log.within b e.part) _ _ fun v hv =>
        hb v (List.mem_of_mem_take (List.mem_of_mem_drop hv))]
    have := hp e he
    rwa [partIn, if_pos (.inr (.inr hl))] at this

theorem slice_known (hw : 0 < width st) (hn : ¬ m.went) (hl : m.last = some s) {d p u}
    (e : gotUp h T known m j s l x = (.spread d, p, u)) : h' (.slice u) = h (.slice u) := by
  obtain rfl : Step.spread = s := step_of (congrArg Prod.fst e)
  have e1 := (Twins.gotUp_fst ..).symm.trans (congrArg Prod.fst e)
  unfold gotUp at e
  dsimp only at e
  rw [if_neg (not_not.2 hl), e1] at e
  obtain rfl := (Prod.mk.inj (Prod.mk.inj e).2).2
  split_ifs
  · exact hk.zero
  simp only [bodyOf]
  by_cases c : x.parts.length ≠ st.n.val
  · rw [if_pos c]; exact hk.bare
  rw [if_neg c]
  split
  · dsimp only
    split_ifs
    exacts [hk.zero, hk.bare]
  · exact hk.bare
  rename_i v k
  obtain ⟨p, k, k'⟩ := Option.map_eq_some_iff.1 k
  obtain ⟨e, he, rfl⟩ := hx p k
  have := hp e he
  rw [partIn, if_neg (by simp [hl, unpack_ne k' hw]), if_neg (by simp [hl]), if_neg hn] at this
  dsimp only at this
  rwa [k'] at this

theorem keys_known (hw : 0 < keysWidth (st := st) (m.squares.getD 0)) (hn : m.went) (hl : m.last = some .spreadKeys)
    {d p z} (e : gotUp h T known m j .spreadKeys l x = (.spreadKeys d, p, some z)) :
    h' (.slice (some z)) = h (.slice (some z)) := by
  have e1 := (Twins.gotUp_fst ..).symm.trans (congrArg Prod.fst e)
  unfold gotUp at e
  dsimp only at e
  rw [if_neg (not_not.2 hl), e1] at e
  obtain ⟨v, k, rfl⟩ := Option.map_eq_some_iff.1 (Prod.mk.inj (Prod.mk.inj e).2).2
  obtain ⟨p, k, k'⟩ := Option.bind_eq_some_iff.1 k
  obtain ⟨e, he, rfl⟩ := hx p k
  have := hp e he
  replace k' : unpackF (Log.within b e.part) (keysWidth (st := st) (m.squares.getD 0)) = some v := k'
  rw [partIn, if_neg (by simp [hl, unpack_ne k' hw]), if_neg (by simp [hl]), if_pos hn] at this
  dsimp only at this
  rwa [k'] at this
end Shapes

/-! ## The stages -/

variable (known m b y y') in
structure Second : Prop extends First known m b y y' where
  ids : ∀ l, ∀ d ∈ m.held l, y'.2.2.1 (.id (runOf (host y).plan m, l, d)) = y.2.2.1 (.id (runOf (host y).plan m, l, d))
  headed : Headed y.2.2.1 y'.2.2.1 m b (runOf (host y).plan m)
variable (known m b y y') in
structure Third : Prop extends Second known m b y y' where
  counted : countedOf (host y').plan m = countedOf (host y).plan m
variable (T Nm vk known m t j b y y') in
structure Fourth : Prop extends Third known m b y y' where
  go : (host y').plan.go (countedOf (host y).plan m) (m.squares.getD 0) =
    (host y).plan.go (countedOf (host y).plan m) (m.squares.getD 0)
  go' : let q := (host y).plan; let u := (m.squares <|> decoded q m (view q m (inbox T Nm vk known m t j b y)).1).getD 0
    (host y').plan.go (countedOf q m) u = q.go (countedOf q m) u

section Stages
variable (ht : Tidy (committee st) m) (hl : m.last ≠ some .reveal) (k : Learnt T Nm vk known m t j b y y' y'')
include hl
theorem contexts_steady (y : Y G) : contexts T Nm vk known m t j b y = context (host y).plan m := funext fun _ => if_pos hl
theorem counted_arg (a : Second known m b y y') : (fun l => (m.held l).map ((host y').plan.id (runOf (host y').plan m) l)) =
    fun l => (m.held l).map ((host y).plan.id (runOf (host y).plan m) l) := funext fun l => by
  rw [a.run]
  rcases e : m.held l with _ | d
  · rfl
  · exact congrArg some (a.ids l d e)
theorem decoded_eq (a : Third known m b y y') :
    decoded (host y').plan m (view (host y').plan m (inbox T Nm vk known m t j b y')).1 =
      decoded (host y).plan m (view (host y).plan m (inbox T Nm vk known m t j b y)).1 := by
  have c : context (host y').plan m .gather = context (host y).plan m .gather := congrArg Ctx.counted a.counted
  have e : (view (host y').plan m (inbox T Nm vk known m t j b y')).1 .gather =
      (view (host y).plan m (inbox T Nm vk known m t j b y)).1 .gather := by
    show (under _ (context (host y').plan m .gather)).1 .gather = (under _ (context (host y).plan m .gather)).1 .gather
    rw [c]
    exact under_fst (inboxAt_eq a.marked a.parted fun _ => ⟨by rw [contexts_steady hl, contexts_steady hl, c], fun e => by cases e⟩).1 _
  unfold decoded
  rw [e]
  rfl
include ht k
theorem Learnt.second (a : First known m b y y') : Second known m b y y'' :=
  ⟨k.first, fun l d e => k (.hash (.id (runOf (host y).plan m, l, d))) (a.run ▸ mem_held (ht.held l (by rw [e]; rfl)) e),
    fun e he u hu => k (.hash u) (mem_post he (by
      rw [contexts_steady hl, postIn_eq a.marked]
      show u ∈ postIn _ m (runOf (host y').plan m) _ _
      rw [a.run]
      exact hu))⟩
theorem Learnt.third (a : Second known m b y y') : Third known m b y y'' := by
  have s := k.second ht hl a.toFirst
  refine ⟨s, ?_⟩
  show y''.2.2.1 (.counted (runOf (host y'').plan m, _)) = y.2.2.1 (.counted (runOf (host y).plan m, _))
  rw [counted_arg hl s, s.run]
  refine k (.hash _) (mem_fixed ?_)
  rw [← counted_arg hl a, ← a.run]
  simp [fixedIn]
theorem Learnt.fourth (a : Third known m b y y') : Fourth T Nm vk known m t j b y y'' := by
  refine ⟨k.third ht hl a.toSecond, k (.hash (.go _)) (mem_fixed ?_), k (.hash (.go _)) (mem_fixed ?_)⟩
  · rw [← a.counted]; simp [fixedIn]
  · rw [← a.counted, ← decoded_eq hl a]; simp [fixedIn]
end Stages

variable (y') in
/-- The plan in which each seed gives the key ek. -/
def keyed (ek : Block 1568) : Plan F (τ G) :=
  { (host y').plan with kem := ⟨fun a => (ek, a), (host y').plan.kem.encaps, (host y').plan.kem.decaps⟩ }
theorem keyed_mix (ek) : keyed y' ek = mix (host y).plan (keyed y' ek) := rfl
theorem follow_eq (n : Member F (τ G)) (ek i o) : follow n j y' ek i o =
    mend (((_root_.Seed.Phase.round (if n.last = some .reveal then (host y').plan else keyed y' ek)
      ((host y').tablesOf n i) ((host y').env j) n i).map (·.1)).getD n) o := by
  unfold follow mend keyed
  dsimp only
  generalize Option.getD _ n = n'
  rcases o with _ | ⟨_, u, _⟩
  · rfl
  cases u
  case state x =>
    have : ∀ f g, f = g → ({ n' with shares := f } : Member F (τ G)) = { n' with shares := g } := fun _ _ e => e ▸ rfl
    dsimp only
    refine this _ _ (funext fun l => ?_)
    by_cases c : ∃ d, x l = some (true, d)
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
  all_goals rfl

theorem settle_steady (hw : 0 < width st) (hb : ∀ v ∈ b, v < 256) (ht : Tidy (committee st) m)
    (hr : m.went → ranks (st := st) (m.squares.getD 0) ≠ []) (hl : m.last ≠ some .reveal) (y₀ : Y G) (σ : Scene F (τ G)) :
    ∃ y', ev (dS y) (settle (wants T Nm vk known m t j b) 7 y₀) σ = (y', σ) ∧ Settled T Nm vk known m t j b y y' := by
  obtain ⟨y', e, a⟩ := ev_settle (y := y) (σ := σ) (fun _ => wants_still (T := T) (Nm := Nm) (vk := vk) (known := known)
    (m := m) (t := t) (j := j) (b := b)) (fun k y' => (1 ≤ k → First known m b y y') ∧
      (2 ≤ k → Second known m b y y') ∧ (3 ≤ k → Third known m b y y') ∧ (4 ≤ k → Fourth T Nm vk known m t j b y y'))
    (fun _ _ _ a _ k => ⟨fun _ => Learnt.first k, fun c => Learnt.second ht hl k (a.1 (by omega)),
      fun c => Learnt.third ht hl k (a.2.1 (by omega)), fun c => Learnt.fourth ht hl k (a.2.2.1 (by omega))⟩)
    7 0 y₀ ⟨nofun, nofun, nofun, nofun⟩
  replace a := a.2.2.2 (by omega)
  have cx : contexts T Nm vk known m t j b y' = contexts T Nm vk known m t j b y := by
    rw [contexts_steady hl, contexts_steady hl, plan_mix y y']
    exact funext (context_mix a.run a.counted a.go)
  have hd : ∀ s, s = .deal → Headed y.2.2.1 y'.2.2.1 m b
      (contextOf st (ctxDown Nm m (contexts T Nm vk known m t j b y s))) := by
    rintro _ rfl
    rw [contexts_steady hl]
    exact a.headed
  refine ⟨y', e, a.marked, ?_, fun s => by rw [cx]; exact postAt_eq a.marked a.parted (hd s), fun ek u v n o hk e => ?_⟩
  · unfold inbox
    rw [cx]
    exact Prod.ext (funext fun s => (inboxAt_eq a.marked a.parted fun _ => ⟨rfl, hd s⟩).1)
      (funext fun s => (inboxAt_eq a.marked a.parted fun _ => ⟨rfl, hd s⟩).2)
  rw [follow_eq, if_neg (show (lift u v m).last ≠ _ from hl), keyed_mix (y := y)]
  suffices S : Steady (host y).plan (keyed y' ek) ((host y).tablesOf m (inbox T Nm vk known m t j b y))
      ((host y').tablesOf (lift u v m) (inbox T Nm vk known m t j b y)) ((host y).env j) ((host y').env j) m
      (view (host y).plan m (inbox T Nm vk known m t j b y)).1 by
    obtain ⟨n', o', e', u', v', w⟩ := round_mix (a := u) (b := v) S hl n o e
    rw [e']
    exact ⟨u', v', w⟩
  refine ⟨rfl, a.run, a.ids, a.counted, a.go, a.go', hk, fun s hs l d p c g => ?_, fun s hs l d p c g => ?_,
    congrArg (fun d x => x = d) a.marked.bare, fun hs l d p z g => ?_⟩
  · obtain ⟨x, g1, g2⟩ := view_some g
    exact part_known a.marked a.parted hb (part_entry g1) hs g2.symm
  · obtain ⟨x, g1, g2⟩ := view_some g
    obtain rfl : Step.spread = s := step_of (congrArg Prod.fst g2.symm)
    exact slice_known a.marked a.parted hb (part_entry g1) hw (by rw [ht.went, show m.last = _ from hs]; simp) hs g2.symm
  · obtain ⟨x, g1, g2⟩ := view_some g
    have w : m.went := ht.went.2 (.inr (.inl hs))
    refine keys_known a.marked a.parted hb (part_entry g1) ?_ w hs g2.symm
    have := List.length_pos_iff.2 (hr w)
    exact Nat.div_pos (by omega) (by omega)

end Refine.Seed.BatchTop.Proof.Wrap
