import Refine.Seed.Proof.BatchTop.Carries.Read
import Refine.Seed.Proof.BatchTop.TwinsRead

/-! # The calls that the wrapper makes before a round -/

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
open _root_.Seed.Phase (capsule parts trueDeal trueSlices decoded)
open _root_.Seed.Phase.Real (mark)

variable {st : setup.Setup} {G : Given st} (T : Posts) (Nm : Names st) (vk : Holder → Vk)
  (known : List (Part F (τ G))) (m : Member F (τ G)) (t : Trail) (j : F) (b : List ℕ) (y : Y G)

/-- The member after the late posts of a replay. -/
def caughtOf : Member F (τ G) :=
  if m.last = some .reveal then catchUp (host y).plan m (inbox T Nm vk known m t j b y) else m
/-- The input that names the dealing of l in a replay. -/
def namedOf (l : F) : Option (In (frame G).toCore Dig) :=
  let n := caughtOf T Nm vk known m t j b y
  match n.seen .deal l with
  | some (_, .deal d) => some (.id (runOf (host y).plan n, l, d))
  | some (_, .malformed _ u) => some (.id (runOf (host y).plan n, l, fun _ => y.2.2.1 (.part none), mark (frame G).toCore l u))
  | _ => none
def fixedIn : List (In (frame G).toCore Dig) :=
  let q := (host y).plan; let i := inbox T Nm vk known m t j b y; let n := caughtOf T Nm vk known m t j b y
  [.part none, .part (some (failing G)), .slice none, .slice (some 0), .run (nameOf q m, (frameOf q m).joins),
    .run (nameOf q m, (host y).listed m i), .counted (runOf q m, fun l => (m.held l).map (q.id (runOf q m) l)),
    .counted (runOf q n, fun l => if l ∈ active q n then (namedOf T Nm vk known m t j b y l).map y.2.2.1 else none),
    .go (countedOf q m, m.squares.getD 0), .go (countedOf q m, (m.squares <|> decoded q m (view q m i).1).getD 0)]
/-- What the seed s of party l gives in a replay. -/
def seedCalls (l : F) (s : Key) : List (DCall (frame G).toCore Dig) :=
  let q := (host y).plan; let i := inbox T Nm vk known m t j b y; let n := caughtOf T Nm vk known m t j b y
  let r := runOf q n; let H := (host y).tablesOf m i; let sd := seedsIn q m (view q m i).1; let fr := frameOf q n
  [.peek (.keySeed (nameOf q m, l, s)), .peek (.dealt (nameOf q m, fr.joins) l s)] ++
    ((trueDeal q H n sd l).map fun d => [.hash (.id (r, l, d)),
      .hashWeigh r false l (_root_.Seed.Phase.Real.cut (w := (frame G).toCore) d.1),
      .hashWeigh r true l (_root_.Seed.Phase.Real.cut (w := (frame G).toCore) d.1)]).getD [] ++
    (parties st).flatMap fun k => [.peek (.coins ((nameOf q m, fr.joins), l, s, k)),
        .hash (.part (parts (τ := τ G) q H fr l s k)), .hash (.slice (trueSlices q H n sd l k))] ++
      ((capsule q H fr l s k).map fun c => [false, true].flatMap fun κ => .hashStream r κ l k c.2 ::
        ((sd k).map fun s => .hashStream r κ l k (q.kem.decaps (keyPair q H (nameOf q m) k s).2 c.1)).toList).getD []
theorem wants_eq : wants T Nm vk known m t j b y =
    let q := (host y).plan; let i := inbox T Nm vk known m t j b y; let n := caughtOf T Nm vk known m t j b y
    let sd := seedsIn q m (view q m i).1
    (fixedIn T Nm vk known m t j b y ++ ((Log.entriesFrom b 0).getD []).flatMap (fun e =>
      (postIn y.2.2.1 m (contextOf st (ctxDown Nm m (contexts T Nm vk known m t j b y .deal))) (e.sender % 256)
        (Log.within b e.head)).toList ++ [partIn known m (Log.within b e.part)]) ++
      (present (parties st) m.held).map (fun d => In.id (runOf q m, d.1, d.2)) ++
      (parties st).filterMap (namedOf T Nm vk known m t j b y)).map .hash ++
    if m.last ≠ some .reveal then [] else
      [.hash (.read (recorded q n, fun l => if l ∈ active q n then
        some fun l' => q.slice (trueSlices q ((host y).tablesOf m i) n sd l l') else none))] ++
      (present (parties st) sd).flatMap fun u => seedCalls T Nm vk known m t j b y u.1 u.2 := by
  unfold wants seedCalls fixedIn namedOf caughtOf
  rfl

variable {T Nm vk known m t j b y}
theorem active_sub {l} (h : l ∈ active (host y).plan m) : l ∈ committee st :=
  (SessionTop.Proof.Machine.in_sdiff.1 h).1
theorem mem_fixed {a} (h : a ∈ fixedIn T Nm vk known m t j b y) : .hash a ∈ wants T Nm vk known m t j b y := by
  rw [wants_eq]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h))))
theorem mem_post {e a} (he : e ∈ (Log.entriesFrom b 0).getD []) (h : a ∈ postIn y.2.2.1 m
    (contextOf st (ctxDown Nm m (contexts T Nm vk known m t j b y .deal))) (e.sender % 256) (Log.within b e.head)) :
    .hash a ∈ wants T Nm vk known m t j b y := by
  rw [wants_eq]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, List.mem_append_left _ (Option.mem_toList.2 h)⟩)))))
theorem mem_part {e} (he : e ∈ (Log.entriesFrom b 0).getD []) :
    .hash (partIn known m (Log.within b e.part)) ∈ wants T Nm vk known m t j b y := by
  rw [wants_eq]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, List.mem_append_right _ (List.mem_singleton_self _)⟩)))))
theorem mem_held {l d} (hl : l ∈ committee st) (h : m.held l = some d) :
    .hash (.id (runOf (host y).plan m, l, d)) ∈ wants T Nm vk known m t j b y := by
  rw [wants_eq]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨(l, d), Session.Proof.mem_present.2 ⟨List.mem_toFinset.1 hl, h⟩, rfl⟩))))
theorem mem_named {l a} (hl : l ∈ committee st) (h : namedOf T Nm vk known m t j b y l = some a) :
    .hash a ∈ wants T Nm vk known m t j b y := by
  rw [wants_eq]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _
    (List.mem_filterMap.2 ⟨l, List.mem_toFinset.1 hl, h⟩)))
theorem mem_read (hl : m.last = some .reveal) : let q := (host y).plan; let i := inbox T Nm vk known m t j b y
    let n := caughtOf T Nm vk known m t j b y
    .hash (.read (recorded q n, fun l => if l ∈ active q n then some fun l' =>
      q.slice (trueSlices q ((host y).tablesOf m i) n (seedsIn q m (view q m i).1) l l') else none)) ∈
      wants T Nm vk known m t j b y := by
  rw [wants_eq]
  dsimp only
  rw [if_neg (not_not.2 hl)]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
theorem mem_seed (hl : m.last = some .reveal) {l s c}
    (h : seedsIn (host y).plan m (view (host y).plan m (inbox T Nm vk known m t j b y)).1 l = some s)
    (hc : c ∈ seedCalls T Nm vk known m t j b y l s) : c ∈ wants T Nm vk known m t j b y := by
  have : l ∈ active (host y).plan m := by_contra fun k => by rw [seedsIn, if_neg k] at h; cases h
  rw [wants_eq]
  dsimp only
  rw [if_neg (not_not.2 hl)]
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨(l, s), Session.Proof.mem_present.2 ⟨List.mem_toFinset.1 (active_sub this), h⟩, hc⟩))
theorem wants_still : ∀ c ∈ wants T Nm vk known m t j b y, Still c := by
  intro c hc
  rw [wants_eq] at hc
  rcases List.mem_append.1 hc with k | k
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 k; trivial
  split_ifs at k
  · cases k
  rcases List.mem_append.1 k with k | k
  · rw [List.mem_singleton.1 k]; trivial
  obtain ⟨u, -, k⟩ := List.mem_flatMap.1 k
  unfold seedCalls at k
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with ((rfl | rfl) | k) | ⟨l, -, (rfl | rfl | rfl) | k⟩
  any_goals trivial
  · generalize trueDeal (host y).plan _ _ _ _ = o at k
    rcases o with _ | d
    · cases k
    simp only [Option.map_some, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl <;> trivial
  · generalize capsule (host y).plan _ _ _ _ _ = o at k
    rcases o with _ | d
    · cases k
    simp only [Option.map_some, Option.getD_some, List.mem_flatMap, List.mem_cons, Option.mem_toList,
      Option.map_eq_some_iff] at k
    obtain ⟨κ, -, rfl | ⟨s, -, rfl⟩⟩ := k <;> trivial

variable (y) (y' : Y G)
theorem plan_mix : (host y').plan = mix (host y).plan (host y').plan := rfl
variable (T Nm vk known m t j b) (y'' : Y G) in
/-- The draws y'' hold the answers to the calls that y' wants. -/
def Learnt : Prop := ∀ c ∈ wants T Nm vk known m t j b y', Has y y'' c
variable (known m b) in
/-- The first stage: the marks, the parts of the delivery and the member's run. -/
structure First : Prop where
  marked : Marked y.2.2.1 y'.2.2.1
  parted : Parted y.2.2.1 y'.2.2.1 known m b
  run : runOf (host y').plan m = runOf (host y).plan m
variable {y y'} {y'' : Y G}
theorem Learnt.first (k : Learnt T Nm vk known m t j b y y' y'') : First known m b y y'' :=
  ⟨⟨k _ (mem_fixed (by simp [fixedIn])), k _ (mem_fixed (by simp [fixedIn])), k _ (mem_fixed (by simp [fixedIn])),
    k _ (mem_fixed (by simp [fixedIn]))⟩, fun _ he => k _ (mem_part he),
    k (.hash (.run (nameOf (host y').plan m, (frameOf (host y').plan m).joins))) (mem_fixed (by simp [fixedIn]))⟩

variable (T Nm vk known m t j b y y') in
/-- What the wrapper needs after its passes: the inbox, the posts that the trail keeps, and the state that the round
reaches, given the member's own key. -/
structure Settled : Prop where
  marked : Marked y.2.2.1 y'.2.2.1
  inbox : inbox T Nm vk known m t j b y' = inbox T Nm vk known m t j b y
  posts : ∀ s, postAt y'.2.2.1 T Nm vk known m j b (contexts T Nm vk known m t j b y' s) s =
    postAt y.2.2.1 T Nm vk known m j b (contexts T Nm vk known m t j b y s) s
  round : let q := (host y).plan; let i := BatchTop.inbox T Nm vk known m t j b y
    ∀ ek u v n o, (m.last = some .join → ek = _root_.Seed.Phase.myKey q ((host y).tablesOf m i) ((host y).env j) m) →
      _root_.Seed.Phase.round q ((host y).tablesOf m i) ((host y).env j) m i = some (n, o) →
      Near n (follow (lift u v m) j y' ek i o)

end Refine.Seed.BatchTop.Proof.Wrap
