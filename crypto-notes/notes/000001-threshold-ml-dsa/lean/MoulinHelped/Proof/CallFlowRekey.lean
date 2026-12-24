import MoulinHelped.Proof.CallFlowTwin
import MoulinHelped.Proof.CallSteps
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} (S : Finset (Party G)) (K : Size) (key : KeyInfo) (x y : ℕ × ℕ)

abbrev hk (x : ℕ × ℕ) (h : RoundLog G) : RoundLog G := h.map fun e => (lk S K key x e.1, e.2)
theorem gather_twin (l : Link G) : gather (lk S K key x l) = gather (lk S K key y l) := rfl
theorem fields_twin (l : Link G) : (lk S K key x l).fields = (lk S K key y l).fields := by
  simp only [Link.fields, Twin.flights S K key x y]; rfl
theorem forms_twin : Field.entry (tk S K key x) = Field.entry (tk S K key y) ∧ Field.pieceAt (tk S K key x) = Field.pieceAt (tk S K key y) := by
  rcases K with ⟨K, _ | k, w, T⟩ <;>
  refine ⟨funext₂ fun j f => ?_, funext₂ fun j f => ?_⟩ <;> cases f <;>
    rfl

theorem taken_twin (l : Link G) : @sortMessages G (lk S K key x l) = @sortMessages G (lk S K key y l) := rfl
theorem sentForm_twin (l : Link G) : sentForm (lk S K key x l) = sentForm (lk S K key y l) := by
  rcases K with ⟨K, _ | k, w, T⟩ <;> funext j f <;> cases f <;> rfl

theorem parts_twin (l : Link G) : parts (lk S K key x l) = parts (lk S K key y l) := by
  funext j d; simp only [parts, fields_twin S K key x y, sentForm_twin S K key x y]
theorem formed_twin (l : Link G) : @formReply G (lk S K key x l) = @formReply G (lk S K key y l) := by
  rcases K with ⟨K, _ | k, w, T⟩ <;> (funext m w v; simp only [formReply, fields_twin S _ key x y, Twin.vectors S _ key x y, Twin.gotAt S _ key x y]; rfl)

theorem common_twin' : Field.common (tk S K key x) = Field.common (tk S K key y) := by
  rcases K with ⟨K, _ | k, w, T⟩ <;> funext f <;> cases f <;> rfl

theorem cut_twin (l : Link G) : (lk S K key x l).cut = (lk S K key y l).cut := by
  rcases K with ⟨K, _ | k, w, T⟩ <;> (funext a b; simp only [Link.cut, fields_twin S _ key x y, common_twin' S _ key x y, (forms_twin S _ key x y).2]; rfl)

theorem handed_twin (l : Link G) : (lk S K key x l).received = (lk S K key y l).received := by
  rcases K with ⟨K, _ | k, w, T⟩ <;> (funext a b j; simp only [Link.received, Twin.placed S _ key x y]; rfl)

theorem common_twin (l : Link G) : (lk S K key x l).common = (lk S K key y l).common := by
  funext a b c d; simp only [Link.common, (forms_twin S K key x y).1]; rfl
theorem dithers_twin (l : Link G) : dithers (lk S K key x l) = dithers (lk S K key y l) := rfl
theorem lk_pair {a b : Link G} (h : a = lk S K key x a) (h' : b = lk S K key y a) : ∃ u, a = lk S K key x u ∧ b = lk S K key y u := ⟨a, h, h'⟩
theorem taking_twin (l : Link G) (v : View G) : Twins (fun a b => (∃ u, a.1 = lk S K key x u ∧ b.1 = lk S K key y u) ∧ a.2 = b.2)
    (taking (lk S K key x l) v) (taking (lk S K key y l) v) := by
  unfold taking
  dsimp only
  rw [cut_twin S K key x y]
  have c (u : Link G) := common_twin S K key x y u
  split_ifs
  all_goals
    refine Twins.then rfl fun _ => Twins.then rfl fun _ => Twins.then rfl fun _ => ?_
    erw [c { l with sid := _, n := _, digest := _ }]
    exact Twins.pure ⟨lk_pair S K key x y rfl rfl, rfl⟩
theorem fails_twin (l : Link G) (h : RoundLog G) : RoundLog.fails (lk S K key x l) (hk S K key x h) = RoundLog.fails (lk S K key y l) (hk S K key y h) := by
  funext i seeds
  simp only [RoundLog.fails, RoundLog.octets, List.getElem?_map]
  cases h[0]? <;> rfl
theorem octets_twin (h : RoundLog G) : RoundLog.octets (hk S K key x h) = RoundLog.octets (hk S K key y h) := by
  funext n i
  simp only [RoundLog.octets, List.getElem?_map]
  cases h[n]? <;> rfl
theorem own_twin (l : Link G) (h : RoundLog G) : RoundLog.own (lk S K key x l) (hk S K key x h) = RoundLog.own (lk S K key y l) (hk S K key y h) := by
  funext i seeds keys
  have hand (u : Link G) (a b) : (lk S K key x u).received (((lk S K key x u).cut a b).getD ⟨[], []⟩) =
      (lk S K key y u).received (((lk S K key y u).cut a b).getD ⟨[], []⟩) := by rw [cut_twin S K key x y, handed_twin S K key x y]
  rcases K with ⟨K, _ | k, w, T⟩
  all_goals
    unfold RoundLog.own
    refine congrArg₂ (fun (p : Coordinator G _) f => p >>= f) rfl (funext fun _ => congrArg₂ (fun (p : Coordinator G _) f => p >>= f) rfl (funext fun _ => ?_))
    simp only [List.zipIdx_map, List.foldl_map, Twin.hands S _ key x y]
    congr 3

theorem ending_twin (l : Link G) (h : RoundLog G) : RoundLog.discloseAndReplay (lk S K key x l) (hk S K key x h) = RoundLog.discloseAndReplay (lk S K key y l) (hk S K key y h) := by
  funext c
  rcases K with ⟨K, _ | k, w, T⟩
  all_goals
    unfold RoundLog.discloseAndReplay
    simp only [fails_twin S _ key x y, octets_twin S _ key x y, own_twin S _ key x y, member_twin S _ key x y, List.map_map,
      List.zipWith_map_right, List.length_map, Twin.packing S _ key x y, (forms_twin S _ key x y).1]
    rfl

theorem hk_snoc (l : Link G) (h : RoundLog G) (e) : hk S K key x h ++ [(lk S K key x l, e)] = hk S K key x (h ++ [(l, e)]) := by
  simp only [hk, List.map_append, List.map_cons, List.map_nil]
theorem Twins.ite {R : α → β → Prop} {c c' : Prop} [Decidable c] [Decidable c'] {p p' : Coordinator G α} {q q' : Coordinator G β} (h : c ↔ c')
    (u : Twins R p q) (u' : Twins R p' q') : Twins R (if c then p else p') (if c' then q else q') := by
  by_cases e : c
  · rwa [if_pos e, if_pos (h.1 e)]
  · rwa [if_neg e, if_neg (mt h.2 e)]
def Early' (a b : Finding G ⊕ PrepResult G × Link G × RoundLog G × (Party G → ℕ)) : Prop := match a, b with
  | .inl u, .inl v => u = v
  | .inr u, .inr v => ∃ l h, u = (u.1, lk S K key x l, hk S K key x h, u.2.2.2) ∧ v = (u.1, lk S K key y l, hk S K key y h, u.2.2.2)
  | _, _ => False
theorem early_twin (task : Bytes) (p : PreCommit G (PrepResult G)) : ∀ l h v r c, Twins (Early' S K key x y)
    (coordBeforeCommit (rk key x) task p (lk S K key x l) (hk S K key x h) v r c) (coordBeforeCommit (rk key y) task p (lk S K key y l) (hk S K key y h) v r c) := by
  induction p with
  | ask z k => exact z.elim
  | done κ => exact fun l h v r c => Twins.pure ⟨l, h, rfl, rfl⟩
  | fail =>
    intro l h v r c
    simp only [coordBeforeCommit, map_eq_pure_bind]
    exact Twins.then (congrFun (ending_twin S K key x y l h) c) fun _ => Twins.pure rfl
  | send s k ih =>
    intro l h v r c
    rw [coordBeforeCommit, coordBeforeCommit]
    dsimp only
    rw [gather_twin S K key x y, taken_twin S K key x y, parts_twin S K key x y, formed_twin S K key x y]
    refine Twins.then rfl fun ⟨w, at'⟩ => ?_
    simp only [fails_twin S K key x y, dithers_twin S K key x y, Twin.haudit S K key x y, Twin.dy S K key x y, List.map_map,
      Function.comp_def, hk_snoc, ending_twin S K key x y, Twin.body S K key x y, Twin.word S K key x y, Twin.clear S K key x y,
      Twin.hgives S K key x y, Twin.squared S K key x y, Twin.shown S K key x y, Twin.rounders S K key x y]
    generalize (if l.n = 0 then at' else c) = c'
    refine Twins.ite Iff.rfl (Twins.pure rfl) (Twins.ite Iff.rfl ?_ (Twins.ite Iff.rfl ?_ ?_))
    all_goals
      refine Twins.then rfl fun word => (taking_twin S K key x y l _).bind ?_
      rintro ⟨a, e⟩ ⟨b, e'⟩ ⟨⟨u, h1, h2⟩, h3⟩
      dsimp only at h1 h2 h3 ⊢
      subst h1 h2 h3
      refine Twins.ite Iff.rfl (Twins.then rfl fun _ => Twins.pure rfl) (Twins.ite Iff.rfl ?_ (ih _ _ _ _ _ _ _))
      exact Twins.then rfl fun names => Twins.ite Iff.rfl (Twins.pure rfl) (Twins.then rfl fun d =>
        Twins.ite Iff.rfl (Twins.then rfl fun _ => Twins.pure rfl) (ih _ _ _ _ _ _ _))

def Late' (R : α → β → Prop) (a : Finding G ⊕ Option α × Link G × (Party G → ℕ)) (b : Finding G ⊕ Option β × Link G × (Party G → ℕ)) : Prop :=
  match a, b with
  | .inl u, .inl v => u = v
  | .inr u, .inr v => Option.Rel R u.1 v.1 ∧ (∃ l, u.2.1 = lk S K key x l ∧ v.2.1 = lk S K key y l) ∧ u.2.2 = v.2.2
  | _, _ => False
theorem serve_twin (a a' : OnlineRun G) (z : Ask) : Twins (G := G) (fun u v => u.1 = v.1)
    (oracles (State.serve GameState.init.2 a z)) (oracles (State.serve GameState.init.2 a' z)) := by
  cases z
  case store => exact Twins.pure rfl
  case report => exact Twins.pure rfl
  all_goals exact twins_oracles _ fun _ => rfl
theorem late_step (W : List (Party G)) (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G α) (l : Link G) : coordAfterCommit W (.send s k) l =
    coordAfterCommit W (.send { s with step := .other } k) { l with live := Linking.liveAt s l.live } := by
  funext v X new opens c due
  rw [coordAfterCommit, coordAfterCommit]
  rcases s with ⟨body, echo, lists, spread, step⟩
  cases step <;> rfl
theorem plain_twin : (tk S K key x).parties = (tk S K key y).parties ∧ (tk S K key x).partyList = (tk S K key y).partyList ∧
    (tk S K key x).f = (tk S K key y).f ∧ Field.entry (tk S K key x) = Field.entry (tk S K key y) := ⟨rfl, rfl, rfl, (forms_twin S K key x y).1⟩
theorem late_twin (W : List (Party G)) {R : α → β → Prop} {p : PostCommit G α} {q : PostCommit G β} (h : Both R p q) : ∀ l v X new opens c due, Twins (Late' S K key x y R)
    (coordAfterCommit W p (lk S K key x l) v X new opens c due) (coordAfterCommit W q (lk S K key y l) v X new opens c due) := by
  induction h with
  | done r =>
    intro l v X new opens c due
    simp only [coordAfterCommit]
    rw [gather_twin S K key x y, parts_twin S K key x y]
    refine Twins.then rfl fun _ => Twins.pure ?_
    split_ifs <;> first
      | contradiction
      | rfl
      | exact ⟨.some r, ⟨l, rfl, rfl⟩, rfl⟩
  | fail =>
    intro l v X new opens c due
    simp only [coordAfterCommit]
    rw [gather_twin S K key x y]
    refine Twins.then rfl fun _ => Twins.pure ?_
    split_ifs <;> first
      | contradiction
      | rfl
      | exact ⟨.none, ⟨l, rfl, rfl⟩, rfl⟩
  | ask z _ ih =>
    intro l v X new opens c due
    rw [coordAfterCommit, coordAfterCommit]
    exact (serve_twin _ _ z).bind fun a b e => e ▸ ih _ _ _ _ _ _ _ _
  | spend M m e _ ih =>
    intro l v X new opens c due
    rw [coordAfterCommit, coordAfterCommit]
    simp only [State.serve, e]
    exact (twins_oracles (R := fun u v => u.1 = v.1) _ fun _ => rfl).bind fun a b e => e ▸ ih _ _ _ _ _ _ _ _
  | fly s _ ih =>
    intro l v X new opens c due
    rw [late_step, late_step W s _ (lk S K key y l)]
    change Twins _ (coordAfterCommit W _ (lk S K key x { l with live := Linking.liveAt s l.live }) _ _ _ _ _ _)
      (coordAfterCommit W _ (lk S K key y { l with live := Linking.liveAt s l.live }) _ _ _ _ _ _)
    generalize ({ l with live := Linking.liveAt s l.live } : Link G) = l
    rw [coordAfterCommit, coordAfterCommit]
    simp only [gather_twin S K key x y, taken_twin S K key x y, parts_twin S K key x y, formed_twin S K key x y, plain_twin S K key x y]
    refine Twins.then rfl fun _ => Twins.ite Iff.rfl (Twins.pure rfl) (Twins.ite Iff.rfl (Twins.pure rfl) ?_)
    generalize (if s.lists ∨ s.echo = ∅ then fit G.point _ _ _ else some 0 : Option (ℕ → Vals)) = o
    rcases o with _ | f
    swap
    · refine Twins.ite Iff.rfl (Twins.pure ⟨.none, ⟨l, rfl, rfl⟩, rfl⟩) ((taking_twin S K key x y _ _).bind ?_)
      rintro ⟨a, e⟩ ⟨b, e'⟩ ⟨⟨u, h1, h2⟩, h3⟩
      dsimp only at h1 h2 h3 ⊢
      subst h1 h2 h3
      exact ih _ _ { u with taken := _ } _ _ _ _ _ _
    · exact Twins.pure rfl

theorem brief_twin (W : List (Party G)) {R : α → β → Prop} {p : PostCommit G α} {q : PostCommit G β} (h : Both R p q) : ∀ l v X new c,
    Twins Eq (fastSession W p (lk S K key x l) v X new c) (fastSession W q (lk S K key y l) v X new c) := by
  all_goals
    induction h with
    | done r =>
      intro l v X new c
      simp only [fastSession]
      exact Twins.then rfl fun _ => Twins.pure rfl
    | fail =>
      intro l v X new c
      simp only [fastSession]
      exact Twins.then rfl fun _ => Twins.pure rfl
    | ask z _ ih =>
      intro l v X new c
      rw [fastSession, fastSession]
      exact (serve_twin _ _ z).bind fun a b e => e ▸ ih _ _ _ _ _ _
    | spend M m e _ ih =>
      intro l v X new c
      rw [fastSession, fastSession]
      simp only [State.serve, e]
      exact (twins_oracles (R := fun u v => u.1 = v.1) _ fun _ => rfl).bind fun a b e => e ▸ ih _ _ _ _ _ _
    | fly s _ ih =>
      intro l v X new c
      rw [fastSession, fastSession]
      dsimp only
      cases hs : s.step
      case testValue cc =>
        have e1 := parts_twin S K key x y { l with live := (List.range 32).countP (cc · ≠ none) }
        have e2 := fields_twin S K key x y { l with live := (List.range 32).countP (cc · ≠ none) }
        simp only [lk] at e1 e2
        simp only [e1, e2]
        refine Twins.then rfl fun w' => Twins.ite Iff.rfl (Twins.pure rfl) ?_
        try (refine Twins.ite Iff.rfl (Twins.pure rfl) ?_)
        refine Twins.then rfl fun a => (taking_twin S _ key x y { l with live := (List.range 32).countP (cc · ≠ none) } _).bind ?_
        rintro ⟨u1, e⟩ ⟨u2, e'⟩ ⟨⟨u, h1, h2⟩, h3⟩
        dsimp only at h1 h2 h3 ⊢
        subst h1 h2 h3
        exact ih _ _ _ _ _ _ _
      all_goals
        simp only [parts_twin S _ key x y, fields_twin S _ key x y]
        refine Twins.then rfl fun w' => Twins.ite Iff.rfl (Twins.pure rfl) ?_
        try (refine Twins.ite Iff.rfl (Twins.pure rfl) ?_)
        first
          | exact Twins.pure rfl
          | (refine Twins.then rfl fun a => (taking_twin S _ key x y l _).bind ?_
             rintro ⟨u1, e⟩ ⟨u2, e'⟩ ⟨⟨u, h1, h2⟩, h3⟩
             dsimp only at h1 h2 h3 ⊢
             subst h1 h2 h3
             exact ih _ _ _ _ _ _ _)

theorem Twins.rel {R R' : α → β → Prop} {p : Coordinator G α} {q : Coordinator G β} (h : Twins R p q) (u : ∀ a b, R a b → R' a b) :
    Twins R' p q := by
  have := h.bind (R' := R') (f := fun a => (Pure.pure a : Coordinator G α)) (f' := fun b => (Pure.pure b : Coordinator G β))
    fun a b r => Twins.pure (u a b r)
  simpa only [bind_pure] using this
def Waved' {γ : Type} (u v : Finding G ⊕ γ) : Prop := match u, v with
  | .inl u, .inl v => u = v | .inr _, .inr _ => True | _, _ => False
theorem waves_twin (l : Link G) (W : List (Party G)) (c : Party G → ℕ) (n : ℕ) : ∀ p signed,
    signingSessions (lk S K key x l) W c n (pk' key x p) signed = signingSessions (lk S K key y l) W c n (pk' key y p) signed := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro p signed
    rw [signingSessions, signingSessions]
    refine Twins.eq (Twins.then rfl fun a => ?_)
    dsimp only
    split
    · rename_i ts m e
      erw [e]
      refine Twins.then rfl fun d => ?_
      simp only [map_eq_pure_bind]
      refine Twins.bind (R := Waved') ?_ ?_
      · cases hs : a.fast <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact (late_twin S K key x y W (signing_twin S K key x y l.party p ts m)
            { l with digest := d, start := l.n, attempts := ts.length, fast := false } _ _ _ _ _ _).rel fun u v r =>
            match u, v, r with
              | .inl _, .inl _, r => r | .inr _, .inr _, _ => True.intro | .inl _, .inr _, r => r.elim | .inr _, .inl _, r => r.elim
        · exact (brief_twin S K key x y W (short_twin S K key x y l.party p ts m)
            { l with digest := d, start := l.n, attempts := ts.length, fast := true } _ _ _ _).bind fun u v e =>
            Twins.pure (by subst e; cases u <;> first | exact rfl | exact True.intro)
      rintro (u | u) (v | v) r
      · obtain rfl : u = v := r
        exact Twins.pure rfl
      · exact r.elim
      · exact r.elim
      · exact Twins.then rfl fun _ => Twins.of_eq (ih { p with image := fun τ => if τ ∈ ts then none else p.image τ } _)
    · exact Twins.pure rfl

theorem rekeyed : Rekeyed := fun G a no of S i K n => by
  refine Twins.eq ?_
  unfold batch
  refine Twins.then rfl fun A => Twins.then rfl fun _ => Twins.then rfl fun h => ?_
  have e := early_twin S.toFinset K a.key (a.key.runNo, a.key.keyNo) (no, of)
  rw [← member_twin S.toFinset K a.key (a.key.runNo, a.key.keyNo) (no, of) i]
  refine (e _ _ { party := i, task := .keygen 0, parts := _, runBelow := .inl 0, first := 0, keys := 0 } [] _ _ _).bind ?_
  rintro (u | ⟨κ, l₁, h₁, c⟩) (v | v) r
  · obtain rfl : u = v := r
    exact Twins.pure rfl
  · exact r.elim
  · exact r.elim
  obtain ⟨l, h', e₁, rfl⟩ := r
  cases e₁
  simp only [List.getElem?_map, List.getLast?_map, Option.elim_map, Function.comp_def]
  obtain ⟨S', K', l', e⟩ : ∃ S' K' l', ∀ x, (tk S.toFinset K a.key x).afterCommit = tk S' K' a.key x ∧ (if K.slots = 0 then lk S.toFinset K a.key x l
      else { lk S.toFinset K a.key x l with task := (tk S.toFinset K a.key x).afterCommit, n := 17 }) = lk S' K' a.key x l' := by
    rcases K with ⟨K, _ | k, w, T⟩
    exacts [⟨_, _, l, fun _ => ⟨rfl, rfl⟩⟩, ⟨(tk S.toFinset ⟨K, k + 1, w, T⟩ a.key (0, 0)).holders, ⟨K, 0, 0, T⟩, { l with n := 17 }, fun _ => ⟨rfl, rfl⟩⟩]
  erw [(e (a.key.runNo, a.key.keyNo)).2, (e (no, of)).2, (e (a.key.runNo, a.key.keyNo)).1, (e (no, of)).1]
  refine Twins.of_eq (congrArg _ (Twins.eq ?_))
  refine (late_twin S' K' a.key (a.key.runNo, a.key.keyNo) (no, of) _
    (loading_twin S' K' a.key (a.key.runNo, a.key.keyNo) (no, of) i _ _) l' _ _ _ _ _ _).bind ?_
  rintro (u | ⟨_ | p, l₁, c₁⟩) (v | ⟨_ | p', l₂, c₂⟩) r <;> try exact r.elim
  · obtain rfl : u = v := r
    exact Twins.pure rfl
  · exact Twins.pure rfl
  · cases r.1
  · cases r.1
  · obtain ⟨r, ⟨l₃, h1, h2⟩, h3⟩ := r
    dsimp only at r h1 h2 h3
    subst h1 h2 h3
    obtain ⟨u, rfl, rfl⟩ := Option.rel_some_some.1 r
    exact Twins.of_eq (waves_twin S' K' a.key (a.key.runNo, a.key.keyNo) (no, of) l₃ _ c₁ n u false)

end MoulinHelped.ByteBlame.Road
