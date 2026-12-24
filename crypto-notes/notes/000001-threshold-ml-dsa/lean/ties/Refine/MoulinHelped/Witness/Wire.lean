import Refine.MoulinHelped.Witness.LongClaim
import Refine.MoulinHelped.Witness.Room
import MoulinHelped.Proof.Game.Field.Small
import MoulinHelped.Witness.NonzeroKeyOnBytes.Phase
open MoulinMajority MoulinHelped
/-! # The bytes of the messages of a six-round phase, and the replies that the model's coordinator forms from them -/
noncomputable section
namespace Refine.Helped.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.ByteMove MoulinHelped.ByteMove.Run MoulinHelped.ByteMove.Run.Sign MoulinHelped.ByteMove.Run.Walk MoulinHelped.ByteMove.Run.OnBytes
open MoulinHelped.Approvals (Does pubs)
open MoulinHelped.ByteBlame.Road (reply_eq testing viewing auditing stepping primed isList)
open MoulinHelped.Witness (waveQ muAt tb)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low2 σ o h} {w : Wires Tri} {s : σ} {t : MoulinHelped.Task Tri}

/-- The bytes of party j's message with the body b in round n + 1 of the phase, where each tag is 0. -/
def wordOf (t : MoulinHelped.Task Tri) (n : ℕ) (b : Message Tri) (j : Sit) : Bytes := (wf t n).flatMap fun
  | f@(.echo ..) => MoulinHelped.pack (f.entry t j) (b.entry j) ++ zeros 64 | .batched _ x => MoulinHelped.pack [x] b.toCoordinator ++ zeros 64
  | .toCoordinator _ x => MoulinHelped.pack x b.toCoordinator | _ => []
theorem wordOf_last (t : MoulinHelped.Task Tri) (b j) : wordOf t 5 b j = MoulinHelped.pack [(true, 1280)] b.toCoordinator := List.append_nil _
/-- A message of one field holds the party's entry and then one tag 0 for each party that gets a piece. -/
def Says (l : Link Tri) (b : Message Tri) (y : Bytes) : Prop := ∀ f, l.fields = [f] → l.party ∈ f.senders l.task →
  let tags := ((f.targets l.task l.party).map fun _ => zeros 32).flatten
  match f with
  | .echo .. => y = MoulinHelped.pack (f.entry l.task l.party) (b.entry l.party) ++ tags | .batched _ x => y = MoulinHelped.pack [x] b.toCoordinator ++ tags
  | .toCoordinator _ x => y = MoulinHelped.pack x b.toCoordinator | _ => True
theorem zero_tags {l : List Sit} {y : List Bytes} (v : List.Forall₂ (fun _ y => y = zeros 32) l y) : y = l.map fun _ => zeros 32 := by
  induction v <;> simp_all
theorem calm_says {L : Low σ o h} (l : Link Tri) (b : Message Tri) : Walk.Calm L 0 (l.message b) fun y _ => Says l b y := by
  by_cases c : ∃ f, l.fields = [f] ∧ l.party ∈ f.senders l.task
  swap; · exact (calm_message l b).mono fun _ _ _ f e u => (c ⟨f, e, u⟩).elim
  obtain ⟨f, e, u⟩ := c
  have one {y} (v : match f with
      | .echo .. => y = MoulinHelped.pack (f.entry l.task l.party) (b.entry l.party) ++ ((f.targets l.task l.party).map fun _ => zeros 32).flatten
      | .batched _ x => y = MoulinHelped.pack [x] b.toCoordinator ++ ((f.targets l.task l.party).map fun _ => zeros 32).flatten
      | .toCoordinator _ x => y = MoulinHelped.pack x b.toCoordinator | _ => True) : Says l b y := fun f' e' _ => by
    obtain rfl : f' = f := List.singleton_inj.1 (e'.symm.trans e)
    exact v
  have tags {x : Bytes} (g : Sit → List Bytes) : Walk.Calm L 0 ((x ++ ·.flatten) <$> (f.targets l.task l.party).mapM fun j => down (.sec (.tag (l.keys j) (g j))))
      fun y _ => y = x ++ ((f.targets l.task l.party).map fun _ => zeros 32).flatten :=
    calm_map ((calm_mapM0 (V := fun _ y _ => y = zeros 32) (fun _ _ _ _ _ v => v) _ fun _ _ => calm_sec (.tag ..) rfl).mono fun y _ v _ _ => by rw [zero_tags v])
  cases f
  case echo | batched =>
    unfold Link.message
    rw [e, List.filter_cons_of_pos (by exact decide_eq_true u), List.filter_nil, List.mapM_cons]
    exact calm_map (calm_bind0 (tags _) fun y _ v => calm_pure fun _ _ _ _ => one (by simpa using v))
  case toCoordinator =>
    unfold Link.message
    rw [e, List.filter_cons_of_pos (by exact decide_eq_true u), List.filter_nil]
    exact calm_pure fun _ => one (by simp)
  all_goals exact (calm_message l b).mono fun _ _ _ => one trivial
theorem can_put_word {L : Low σ o h} {P : Bytes → Wires Tri → σ → Prop} (l : Link Tri) (c : ℕ) (x : Response Tri)
    (go : ∀ y b op s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ → (∀ b', x = .sent b' → b = b' ∧ op = !Sign.Last l ∧ Says l b y) →
      P y { w with links := w.links.set c { l with last := b, isOpen := op } } s₁) : Can L (l.put c x) w s P := by
  cases x with
  | sent b => exact can_modify ((calm_says l b).can fun y s₁ a k v => go y b _ s₁ a k fun _ e => by
      cases e; refine ⟨rfl, congrArg (!·) (congrArg l.fields.any (funext fun f => ?_)), v⟩; cases f <;> rfl)
  | _ => exact can_modify (can_pure (go _ l.last false s rfl keeps_refl fun _ e => by cases e))
theorem two_tags {ι : Type} {l : List ι} (u : l.length = 2) : (l.map fun _ => zeros 32).flatten = zeros 64 := by
  unfold zeros; rw [List.map_const', u, List.flatten_replicate_replicate]
theorem others (k : Script.Kind t) (j : Sit) : (t.partyList.erase j).length = 2 := by
  rw [List.length_erase_of_mem (k.olds j), Task.partyList, length_sort, k.old]; rfl
theorem says_word (k : Script.Kind t) {j e n l b y} (W : WLink t j e n l) (u : n ≤ 5) (v : Says l b y) : y = wordOf t n b j := by
  obtain ⟨rfl, rfl, -⟩ := id W
  have F := W.fields u
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have := v _ (F.trans (List.cons_eq_cons.2 ⟨rfl, rfl⟩)) (k.olds _)
  all_goals simp only [wordOf, wf, onlineRounds, List.getD_cons_succ, List.getD_cons_zero, List.flatMap_singleton, Field.targets, two_tags (others k _)] at this ⊢
  all_goals exact this
theorem opens_word (k : Script.Kind t) {c l e m b z j} (hl : w.links[c]? = some l) (ha : l.runBelow = .inr e) (hr : l.sid.length = 64) (hm : m.length < 2 ^ 100)
    (seat : l.party = j) (task : l.task = t) (n19 : l.n = 19) (t0 : l.attempts = 0) (d : Does o (.online (.sign e [0] m)) (L.core s) (.sent b) z) :
    ∃ l' s', L.Makes (.sign c (encode [l.sid, counted [0], m, [2]])) (w, s) (some (wordOf t 0 b j)) ({ w with links := w.links ++ [l'] }, s') ∧ L.core s' = z ∧
      WLink t j (L.core s).2.runs.length 0 l' ∧ l'.last = b ∧ l'.isOpen := by
  suffices Can L.toLow (act kit (.sign c (encode [l.sid, counted [0], m, [2]]))) w s fun y w' s' => ∃ l', y = wordOf t 0 b j ∧ w' = { w with links := w.links ++ [l'] } ∧
      L.core s' = z ∧ WLink t j (L.core s).2.runs.length 0 l' ∧ l'.last = b ∧ l'.isOpen from
    let ⟨_, _, s', p, l', e, a, c⟩ := this; ⟨l', s', e ▸ a ▸ p, c⟩
  refine can_get ?_
  rw [hl]; dsimp only
  rw [small _ _ hr hm, ha]; dsimp only
  refine can_need ⟨rfl, by decide, Or.inr rfl, t0, Finset.mem_Icc.2 ⟨by decide, by decide⟩⟩ (can_down (L.seen s) ?_)
  refine can_calm0 (calm_hash _ _) fun dg s₂ c₂ _ _ => ?_
  obtain ⟨s₁, a₁, c₁, -⟩ := L.wave _ _ _ _ _ _ (c₂.symm ▸ d)
  rw [if_neg (by decide)]
  refine can_down a₁ (can_set (can_put_word _ _ _ fun _ b' op s₃ c₃ _ v => ?_))
  obtain ⟨rfl, rfl, sy⟩ := v b rfl
  let l₁ : Link Tri := { l with
    runBelow := .inr (stepsOf (L.core s)).length, digest := dg, start := l.n, attempts := (counted [0]).tail.length, live := 0, picks := [], fast := decide ((2 : Fin 256) = 1) }
  have W : WLink t j (L.core s).2.runs.length 0 l₁ := ⟨seat, task, rfl, n19, n19, by simp [l₁, stepsOf], nofun, nofun, rfl⟩
  exact ⟨{ l₁ with last := b', isOpen := !Sign.Last l₁ }, says_word k W (by omega) sy, congrArg (fun x => { w with links := x }) (set_last ..), c₃.trans c₁,
    ⟨W.1, W.2, W.3, W.4, W.5, W.6, W.7, W.8, W.9⟩, rfl, (congrArg (!·) (wf_last k W (by omega))).trans rfl⟩
theorem reply_word (k : Script.Kind t) {B : ℕ → Sit → Message Tri} {c j e n l} {Q : GameState Tri → Prop} (u : n < 5) (hl : w.links[c]? = some l)
    (W : WLink t j e n l) (op : l.isOpen) (last : l.last = B n j)
    (tk : n = 4 → ∃ y, MoulinMajority.fit Tri.point t.parties t.f (listOf t (wf t 4) (B 4)) = some y ∧ (y 0 0).1 = 1)
    (step : ∀ (l' : Link Tri) s₁ (r : Broadcast Tri), l'.runBelow = .inr e → l'.fast = false → L.core s₁ = L.core s → r.list = listOf t (wf t n) (B n) → ∃ s₂,
      L.act (.step l' r ⟨fun _ => none, handOf t (wf t n) (B n) j, ∅⟩) s₁ (.sent (B (n + 1) j)) s₂ ∧ Q (L.core s₂) ∧
      (L.core s₂).2.runs.length = (L.core s).2.runs.length ∧ (L.core s₂).2.stored = (L.core s).2.stored ∧ ∃ x ∈ (stepsOf (L.core s₂))[e]?,
        if n + 1 = 3 then ∃ y, x = .testValue y ∧ (List.range 32).countP (y · ≠ none) = 1 else ∀ y, x ≠ .testValue y) :
    ∃ l' s', L.Makes (wmove t B c n j) (w, s) (some (wordOf t (n + 1) (B (n + 1) j) j)) ({ w with links := w.links.set c l' }, s') ∧ Q (L.core s') ∧
      WLink t j e (n + 1) l' ∧ l'.last = B (n + 1) j ∧ l'.isOpen = decide (n + 1 ≠ 5) := by
  obtain rfl := W.seat
  let ν : Sit → Bytes := fun _ => zeros 64
  let ct : Sit → Sit → Bytes := fun _ _ => []
  set F := wf t n with hF
  have plain : ∀ f ∈ F, f ≠ .nonces ∧ ∀ a a', f ≠ .ciphertexts a a' := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp [hF, wf, onlineRounds]
  set x := cutOf t F (B n) ν ct l.party with hx
  set common := commonOf t F (B n) ν
  have cut : l.cut common (privateOf t F (B n) ct l.party) = some x :=
    Walk.cut_eq W.task (W.fields u.le) (fun _ => by simp [ν, zeros]) fun a a' i m _ => ((plain _ m).2 _ _ rfl).elim
  let Post (y : Bytes) (w' : Wires Tri) (s' : σ) : Prop := ∃ l', y = wordOf t (n + 1) (B (n + 1) l.party) l.party ∧ w' = { w with links := w.links.set c l' } ∧ Q (L.core s') ∧
    WLink t l.party e (n + 1) l' ∧ l'.last = B (n + 1) l.party ∧ l'.isOpen = decide (n + 1 ≠ 5)
  suffices Can L.toLow (act kit (.reply c common (privateOf t F (B n) ct l.party))) w s Post from
    let ⟨_, _, s', p, l', e, a, q⟩ := this; ⟨l', s', e ▸ a ▸ p, q⟩
  let w₀ : Wires Tri := { w with links := w.links.set c { l with isOpen := false } }
  have test (s₁) (cs : L.core s₁ = L.core s) : Can L.toLow (ByteBlame.Road.testing kit c x w common l) w₀ s₁ Post := by
    unfold ByteBlame.Road.testing
    refine can_calm0 (calm_spoiled l) fun bad s₂ c₂ _ eb => ?_
    subst eb
    rw [if_neg (by rw [W.n']; omega)]
    show Can L.toLow (viewing kit c x w common ∅ l l.sid) w₀ s₂ Post
    rw [ByteBlame.Road.viewing_none (h := .inl W.short)]
    unfold ByteBlame.Road.sealing
    refine can_calm0 (calm_hash _ _) fun dg s₄ c₄ _ _ => ?_
    dsimp only
    rw [if_neg (by rw [W.n']; omega)]
    set l₁ : Link Tri := { l with sid := l.sid, n := l.n + 1, digest := dg }
    show Can L.toLow (auditing l.task c x w common ∅ none l.sid l₁) w₀ s₄ Post
    rw [auditing, if_neg (by simp only [l₁, W.n']; omega)]
    show Can L.toLow (stepping l.task c x w common ∅ none l₁ 0) w₀ s₄ Post
    have r : l₁.common x w 0 common = Run.heard t F (B n) ν l.sid none :=
      Walk.heard_eq (first := none) W.task rfl ⟨by simp only [l₁, W.n']; omega, fun m => (plain _ m).1 rfl⟩ k.k
    have hd : (primed x w common l₁ 0).received x = handOf t F (B n) l.party :=
      handed_eq (l := primed x w common l₁ 0) (F := F) (b := B n) (ν := ν) (ct := ct) W.task last k.k
    obtain ⟨s₅, a, q, ln, rc, st, hst, testVal⟩ := step (primed x w common l₁ 0) s₄ (Run.heard t F (B n) ν l.sid none) W.at' W.short (c₄.trans (c₂.trans cs)) rfl
    have no : ¬ ((primed x w common l₁ 0).n = 19 ∧ (primed x w common l₁ 0).attempts = 0 ∧ (primed x w common l₁ 0).task.attempts ≠ 0) :=
      fun u => absurd (W.tries.symm.trans u.2.1) (by decide)
    unfold stepping
    dsimp only
    rw [ByteBlame.Road.owing_none _ no (.inl W.short), pure_bind]
    unfold ByteBlame.Road.stepped
    simp only [ByteBlame.Road.deposits_none no]
    rw [r, hd, marked]
    refine can_down (L.seen s₄) (can_down a (can_down (L.seen s₅) ?_))
    dsimp only
    rw [if_neg (by simp [pubs, rc, c₄, c₂, cs]), after'_plain (W.task ▸ k.k)]
    have at₁ : (if (stepsOf (L.core s₄)).length < (stepsOf (L.core s₅)).length then Sum.inr (stepsOf (L.core s₄)).length
        else (primed x w common l₁ 0).runBelow) = .inr e := (if_neg (by simp [stepsOf, ln, c₄, c₂, cs])).trans W.at'
    have lv : 3 ≤ n + 1 → (plainAfter l.task (primed x w common l₁ 0) (Run.heard t F (B n) ν l.sid none) (stepsOf (L.core s₄)) (stepsOf (L.core s₅))).live = 1 := by
      intro v
      simp only [plainAfter, at₁, Sum.getRight?_inr, Option.bind_some, Option.mem_def.1 hst]
      split_ifs at testVal with c3
      · obtain ⟨y, rfl, e⟩ := testVal; exact e
      · cases st <;> first | exact W.live (by omega) | exact (testVal _ rfl).elim
    have W' : WLink t l.party e (n + 1) (plainAfter l.task (primed x w common l₁ 0) (Run.heard t F (B n) ν l.sid none) (stepsOf (L.core s₄)) (stepsOf (L.core s₅))) := by
      refine ⟨rfl, W.task, W.tries, W.start, congrArg (· + 1) W.n', at₁, lv, fun v => ?_, W.short⟩
      obtain rfl : n = 4 := by omega
      obtain ⟨y, a, b⟩ := tk rfl
      have := lv (by omega)
      simp only [plainAfter] at this ⊢
      rw [this, W.task, show (Run.heard t F (B 4) ν l.sid none).list = listOf t (wf t 4) (B 4) from rfl, a]
      simp [b]
    generalize plainAfter l.task (primed x w common l₁ 0) (Run.heard t F (B n) ν l.sid none) (stepsOf (L.core s₄)) (stepsOf (L.core s₅)) = l₂ at W' ⊢
    refine can_put_word _ _ _ fun y b op' s₆ c₆ _ v => ?_
    obtain ⟨rfl, rfl, rd⟩ := v _ rfl
    exact ⟨{ l₂ with last := B (n + 1) l.party, isOpen := !Sign.Last l₂ }, says_word k W' u rd, congrArg (fun x => { w with links := x }) (List.set_set ..), c₆ ▸ q,
      ⟨W'.1, W'.2, W'.3, W'.4, W'.5, W'.6, W'.7, W'.8, W'.9⟩, rfl, (congrArg (!·) (wf_last k W' u)).trans (by simp)⟩
  refine can_get ?_
  rw [hl]
  dsimp only
  rw [reply_eq]
  refine can_get (can_need op (can_modify ?_))
  rw [cut]
  dsimp only [Option.elim]
  rcases ey : x.listed l.party with _ | y
  · exact test s rfl
  have own : Calm L.toLow 0 (l.entry l.last y.1) fun v _ => v = y.2 := by
    rw [hx, Walk.listed_eq] at ey
    obtain ⟨g, m, rfl⟩ := Option.map_eq_some_iff.1 ey
    have m' := (plain _ (List.mem_of_find?_eq_some m)).1
    have m := List.find?_some m
    have m := (of_decide_eq_true m).1
    cases g <;> simp [isList] at m m' <;> exact calm_pure fun _ => by simp [bytesAt, last, W.task]
  exact can_calm0 own fun v s₁ c₁ _ e => can_need e.symm (test s₁ c₁)
theorem wordOf_long (b j) {n} (u : n ≤ 5) : 1 < (wordOf t n b j).length := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rw [wordOf_last, (Byte.pack_length _ _ :)]; decide
  all_goals simp only [wordOf, wf, onlineRounds, List.getD_cons_succ, List.getD_cons_zero, List.flatMap_singleton, List.length_append, zeros, List.length_replicate]; omega
section
variable {G : Setup} {l : Link G} {f : MoulinHelped.Field G} {x : Party G → Bytes}
open MoulinHelped.ByteBlame.Road in
theorem cut_words (e : l.fields = [f]) (fits : ∀ i, ∃ φ v, x i = MoulinHelped.pack φ v ∧
      ByteBlame.sentForm l i f = (φ, 0) :: (f.targets l.task i).map fun _ => ([], 32)) :
    Coordinator.cutAll l (fun i => some (x i ++ ((f.targets l.task i).map fun _ => zeros 32).flatten)) =
      fun i => [(f, x i :: (f.targets l.task i).map fun _ => zeros 32)] := funext fun i => by
  obtain ⟨φ, v, a, b⟩ := fits i
  have := parts_of_formed (l := l) (j := i) (p := [(f, x i :: (f.targets l.task i).map fun _ => zeros 32)]) ⟨e.symm, fun y m => by
    rw [List.mem_singleton.1 m, b, a]
    exact .cons (fills_pack ..) (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => fills_bytes List.length_replicate)))⟩
  rw [Coordinator.cutAll, Option.bind_some]
  rw [show ByteBlame.Road.flat _ = x i ++ ((f.targets l.task i).map fun _ => zeros 32).flatten by simp [ByteBlame.Road.flat]] at this
  rw [this, Option.getD_some]
theorem tag_at {ι : Type} [DecidableEq ι] {L : List ι} {j} (m : j ∈ L) (a z : Bytes) : (a :: L.map fun _ => z).getD (L.idxOf j + 1) [] = z := by
  simp [List.idxOf_lt_length_of_mem m]
theorem reply_echo {nm S φ more} (e : l.fields = [.echo nm S S φ more]) (all : ∀ i, i ∈ S) (two : ∀ i, (S.erase i).length = 2) (v : Party G → Vals) :
    let f : MoulinHelped.Field G := .echo nm S S φ more; let x i := MoulinHelped.pack (f.entry l.task i) (v i)
    ByteBlame.formReply l (Coordinator.cutAll l fun i => some (x i ++ zeros 64)) [] =
      { common := S.flatMap x, own := fun j => (f.sources l.task j).flatMap fun _ => zeros 32 } := by
  intro f x
  have := cut_words (x := x) e fun i => ⟨_, _, rfl, if_neg (not_not.2 (all i))⟩
  simp only [show ∀ i, (((MoulinHelped.Field.echo nm S S φ more).targets l.task i).map fun _ => zeros 32).flatten = zeros 64 from fun i => two_tags (two i)] at this
  rw [this]
  simp only [ByteBlame.formReply, e, List.zipIdx_singleton, List.flatMap_singleton, List.getElem?_cons_zero, Option.elim, List.headD_cons]
  congr 1
  exact funext fun j => List.flatMap_congr fun i m => tag_at (of_decide_eq_true (List.mem_filter.1 m).2) ..
theorem reply_batched {nm y} (e : l.fields = [.batched nm y]) (all : ∀ i, i ∈ l.task.partyList) (two : ∀ i, (l.task.partyList.erase i).length = 2)
    (v : Party G → Vals) : let f : MoulinHelped.Field G := .batched nm y
    ByteBlame.formReply l (Coordinator.cutAll l fun i => some (MoulinHelped.pack [y] (v i) ++ zeros 64)) [] =
      { common := [], own := fun j => (f.sources l.task j).flatMap fun i =>
        MoulinHelped.pack (f.piece l.task).1 (codeword l.task.f (cut (span y) (v i)) (G.point j)) ++ zeros 32 } := by
  intro f
  have := cut_words (x := fun i => MoulinHelped.pack [y] (v i)) e fun i => ⟨_, _, rfl, if_neg (not_not.2 (all i))⟩
  simp only [show ∀ i, (((MoulinHelped.Field.batched nm y).targets l.task i).map fun _ => zeros 32).flatten = zeros 64 from fun i => two_tags (two i)] at this
  rw [this]
  simp only [ByteBlame.formReply, e, List.zipIdx_singleton, List.flatMap_singleton, List.getElem?_cons_zero, Option.elim]
  congr 1
  refine funext fun j => List.flatMap_congr fun i m => congrArg₂ (· ++ ·) ?_ (tag_at (of_decide_eq_true (List.mem_filter.1 m).2) ..)
  rw [← ByteBlame.Road.span_one, ← unpack_pack]; rfl
end
/-- The second message holds a codeword of the values that go to the coordinator. -/
theorem spread {own : Sit → OutputShares} {p : Sit → ReadyBatch} {msg : Bytes} {q₀} (k : Script.Kind t) (V : Keyed.Wv o t own q₀)
    (hq : ∀ j, q₀ j = waveQ t j (p j) [0] msg (muAt o (p j) msg)) (i j : Sit) :
    (V.B 1 i).entry j = codeword t.f (cut (0, 1536) (V.B 1 i).toCoordinator) (Tri.point j) := by
  have e : ∃ m κ, waveQ t i (p i) [0] msg (muAt o (p i) msg) = .send m κ ∧ ∀ r l, ∃ m' κ', (Witness.servedW o (κ r l)).2 = .send m' κ' ∧
      ∀ y, ∃ x, (m'.body y).toCoordinator = cut (0, 1536) x ∧ (m'.body y).entry j = if j ∈ t.parties then codeword t.f (cut (0, 1536) x) (Tri.point j) else 0 := by
    simp only [waveQ, signing, openBatched, exchange, ask, PartySteps.bind_eq, PartySteps.bind, Functor.map]
    exact ⟨_, _, rfl, fun _ _ => ⟨_, _, rfl, fun _ => ⟨_, rfl, rfl⟩⟩⟩
  obtain ⟨m, κ, e, go⟩ := e
  have s := (V.late 0 (by omega) i m κ ((V.first i).trans ((hq i).trans e)) { list := listOf t (wf t 0) (V.B 0) } rfl).2
  obtain ⟨m₁, κ₁, e₁, b₁, -⟩ := V.flies 1 (by omega) i
  obtain ⟨m', κ', e', w⟩ := go _ _
  rw [s, e₁] at e'
  cases e'
  obtain ⟨x, a, b⟩ := w (own i)
  rw [← b₁, a, b, if_pos (k.old ▸ mem_univ j)]
  exact congrArg (codeword _ · _) (funext fun n => by simp only [cut]; split_ifs <;> rfl)
/-- The replies of the run are those that the model's coordinator forms from the messages. -/
theorem longReply_words {key : KeyInfo} (home : key.committee = 0) {own : Sit → OutputShares} {p : Sit → ReadyBatch} {msg : Bytes} {q₀}
    (V : Keyed.Wv o (tb key) own q₀) (hq : ∀ j, q₀ j = waveQ (tb key) j (p j) [0] msg (muAt o (p j) msg)) {n} (u : n < 5) (j : Sit) :
    longReply (G := roomy Tri) (.batch univ key 4) n (fun i => wordOf (tb key) n (V.B n i) i) j =
      (commonOf (tb key) (wf (tb key) n) (V.B n) fun _ => zeros 64, privateOf (tb key) (wf (tb key) n) (V.B n) (fun _ _ => []) j) := by
  have k : Script.Kind (tb key) := .inr ⟨key, home, rfl⟩
  let l (n : ℕ) : Link (roomy Tri) :=
    { party := j, task := .batch univ key 4, parts := [], runBelow := .inr 0, first := 0, keys := 0, n := n, attempts := 1, live := 1, taken := 1 }
  have echo (n nm φ) (e : (l n).fields = [.echo nm (tb key).partyList (tb key).partyList φ []])
      (e' : wf (tb key) n = [.echo nm (tb key).partyList (tb key).partyList φ []]) :
      longReply (G := roomy Tri) (.batch univ key 4) n (fun i => wordOf (tb key) n (V.B n i) i) j =
        (commonOf (tb key) (wf (tb key) n) (V.B n) fun _ => zeros 64, privateOf (tb key) (wf (tb key) n) (V.B n) (fun _ _ => []) j) := by
    have := reply_echo (l := l n) e k.olds (others k) fun i => (V.B n i).entry i
    simp only [wordOf, commonOf, privateOf, e', List.flatMap_singleton]
    exact congrArg (fun v : ByteBlame.View (roomy Tri) => (v.common, v.own j)) this
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact echo _ _ _ rfl rfl
  · have := reply_batched (l := l 1) (nm := "w") (y := (true, 1536 * 1)) rfl k.olds (others k) fun i => (V.B 1 i).toCoordinator
    simp only [wordOf, commonOf, privateOf, show wf (tb key) 1 = [.batched "w" (true, 1536 * 1)] from rfl, List.flatMap_singleton, spread k V hq]
    exact congrArg (fun v : ByteBlame.View (roomy Tri) => (v.common, v.own j)) this
  all_goals exact echo _ _ _ rfl rfl
end Refine.Helped.Honest
