import MoulinHelped.Proof.GatePassBase
import MoulinHelped.Proof.GateTags
open MoulinHelped.Approvals MoulinHelped.OnBytes
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Gate
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open MoulinHelped.Approvals (D Trace)
variable {G : Setup} {k : Kit G} {g : Fix'} {z z' : St G} {d d' : Hosts G} {s : OnBytes.Log G} {w w' : Wires G} {τ τ' : Trace G}

theorem Joint.same (h : Joint d s w) (a : d'.traces = d.traces) (b : tags w' = tags w) : Joint d' s w' :=
  ⟨b ▸ h.seats, a ▸ b ▸ h.count, a ▸ b ▸ h.traces⟩
theorem Joint.set (h : Joint d s w) {c} (e : d.traces[c]? = some τ) (a : d'.traces = d.traces.set c τ') (b : tags w' = tags w)
    (u : τ'.party = τ.party ∧ τ'.joins = τ.joins ∧ (τ.joins = false → τ'.live = τ.live)) : Joint d' s w' := by
  refine ⟨b ▸ h.seats, by rw [a, b, List.length_set, h.count], fun c' τ₁ x m n => ?_⟩
  rw [b] at n
  rw [a, List.getElem?_set] at m
  split_ifs at m with v
  · cases m; subst v
    obtain ⟨p, q⟩ := h.traces c τ x e n
    exact ⟨u.1.trans p, fun r => ⟨u.2.1.trans (q r).1, fun y => (q r).2 ((u.2.2 (q r).1).symm.trans y)⟩⟩
  · exact h.traces c' τ₁ x m n
theorem Joint.add (h : Joint d s w) {x} (a : d'.traces = d.traces ++ [τ]) (b : tags w' = tags w ++ [x])
    (u : τ.party = x.1 ∧ τ.live = true ∧ (x.2 → τ.joins = false)) : Joint d' { s with parties := s.parties ++ [x.1] } w' := by
  refine ⟨by rw [b, List.map_append, h.seats]; rfl, by simp [a, b, h.count], fun c τ₁ y m n => ?_⟩
  rw [a] at m; rw [b] at n
  rcases lt_or_ge c d.traces.length with v | v
  · rw [List.getElem?_append_left v] at m; rw [List.getElem?_append_left (h.count ▸ v)] at n
    exact h.traces c τ₁ y m n
  · rw [List.getElem?_append_right v] at m; rw [List.getElem?_append_right (h.count ▸ v)] at n
    cases List.mem_singleton.1 (List.mem_of_getElem? m); cases List.mem_singleton.1 (List.mem_of_getElem? n)
    exact ⟨u.1, fun r => ⟨u.2.2 r, fun y => by rw [u.2.1] at y; cases y⟩⟩
theorem Joint.restart (h : Joint d s w) {i} (a : d'.traces = d.traces.map fun τ => { τ with live := τ.live && k.host τ.party ≠ i }) (y) :
    Joint d' (s.after k (.inl (.restart i)) y) w := by
  refine ⟨h.seats, by rw [a, List.length_map, h.count], fun c τ₁ x m n => ?_⟩
  rw [a, List.getElem?_map, Option.map_eq_some_iff] at m
  obtain ⟨τ, m, rfl⟩ := m
  obtain ⟨p, q⟩ := h.traces c τ x m n
  refine ⟨p, fun r => ⟨(q r).1, fun v => List.mem_append.2 ?_⟩⟩
  have e : s.parties[c]? = some τ.party := by rw [h.seats, List.getElem?_map, n, p]; rfl
  rcases Bool.and_eq_false_iff.1 v with v | v
  · exact .inl ((q r).2 v)
  · exact .inr (List.mem_filter.2 ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 e).1, decide_eq_true ⟨_, e, by simpa using v⟩⟩)
theorem Joint.ended (h : Joint d s w) {c x} (a : Holds [c] x) (n : ∀ τ ∈ d.traces[c]?, τ.joins = false → τ.live = false) :
    (univ.filter fun j => ∃ l ∈ w.links[c]?, l.party = j ∧ (l.task matches .batch ..)) ⊆ Gate.ended s x := fun j hj => by
  obtain ⟨l, e, rfl, b⟩ := (mem_filter.1 hj).2
  have t : (tags w)[c]? = some (l.party, l.task matches .batch ..) := by rw [tags, List.getElem?_map, e]; rfl
  have lt : c < d.traces.length := h.count ▸ (List.getElem?_eq_some_iff.1 t).1
  have q := (h.traces c _ _ (List.getElem?_eq_getElem lt) t).2 b
  exact mem_filter.2 ⟨mem_univ _, c, q.2 (n _ (List.getElem?_eq_getElem lt) q.1), a, by rw [h.seats, List.getElem?_map, t]; rfl⟩

variable (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) (J : Joint d s z.1)
include F ok law hz J
theorem pass_start (j data) : Wg k g (starting k j data) d z fun y d' z' =>
    Joint d' (s.after k (.inr (.start j data)) y) z'.1 ∧ Gated k g s z z' (.inr (.start j data)) y := by
  have no (d') (e : d'.traces = d.traces) : Joint d' (s.after k (.inr (.start j data)) none) z.1 ∧ Gated k g s z z (.inr (.start j data)) none :=
    ⟨J.same e rfl, .inr ⟨rfl, rfl, empty_subset _⟩⟩
  have go (d₁) (e : d₁.traces = d.traces) (u : Hosts G → Hosts G) (τ : Trace G) (a : ∀ s, (u s).traces = s.traces ++ [τ])
      (b : τ.party = j ∧ τ.live = true ∧ ∀ v c r, c = 2 ∨ c = 4 → decodeParts data = some (v :: [c] :: r) → τ.joins = false) :
      Wg k g (Approvals.pass (.start j data) id >>= fun y => modify u >>= fun _ => pure y) d₁ z fun y d' z' =>
        Joint d' (s.after k (.inr (.start j data)) y) z'.1 ∧ Gated k g s z z' (.inr (.start j data)) y :=
    wg_bind (wg_pass fun y z' m => by
      rcases tags_hold G k g _ z y z' m with ⟨rfl, t⟩ | ⟨n, x, t, v⟩
      · exact ⟨J.same e t, .inl m⟩
      · obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 n
        exact wg_modify (wg_pure ⟨J.add (e ▸ a _) t ⟨b.1, b.2.1, fun q => let ⟨_, _, _, c, q⟩ := v q; b.2.2 _ _ _ c q⟩, .inl m⟩))
  unfold starting
  refine wg_get ?_
  dsimp only
  split
  swap; · exact wg_fail (no _ rfl)
  rename_i kind _ _ _ _ _ e
  refine wg_need (fun _ => no _ rfl) fun _ => ?_
  split
  swap; · exact wg_fail (no _ rfl)
  have two {v c r} (hc : c = 2 ∨ c = 4) (q : decodeParts data = some (v :: [c] :: r)) {p : Prop} [Decidable (¬ (kind = 2 ∨ kind = 4) ∧ p)] :
      decide (¬ (kind = 2 ∨ kind = 4) ∧ p) = false := by
    cases e.symm.trans q; simp [hc]
  split
  · exact wg_key F ok law hz fun _ d₁ a => wg_need (fun _ => no _ a) fun _ => go d₁ a _ _ (fun _ => rfl) ⟨rfl, rfl, fun _ _ _ c q => two c q⟩
  · exact go d rfl _ _ (fun _ => rfl) ⟨rfl, rfl, fun _ _ _ c q => two c q⟩
theorem pass_reply (c common own) : Wg k g (respond k c common own) d z fun y d' z' =>
    Joint d' s z'.1 ∧ Gated k g s z z' (.inr (.reply c common own)) y := by
  unfold respond
  refine wg_get ?_
  split
  swap
  · rename_i n; exact wg_fail ⟨J, .inr ⟨rfl, rfl, J.ended (List.mem_singleton_self c) fun τ e => (n τ e).elim⟩⟩
  rename_i τ e
  refine wg_need (fun n => ⟨J, .inr ⟨rfl, rfl, J.ended (List.mem_singleton_self c) fun τ' e' _ => ?_⟩⟩) fun _ => ?_
  · cases e.symm.trans e'; simpa using n
  extract_lets stores x w r r' jp jp'
  have go (y d₁) (a : d₁.traces = d.traces) : Wg k g (jp y) d₁ z fun y d' z' =>
      Joint d' s z'.1 ∧ Gated k g s z z' (.inr (.reply c common own)) y := by
    refine wg_hashed F ok law hz fun dg d₂ b => wg_modify (wg_bind (wg_pass fun y z' m => ?_))
    have J' (d₃ : Hosts G) (q : d₃.traces = d₂.traces.set c { τ with r := r', n := τ.n + 1, digest := dg }) : Joint d₃ s z'.1 :=
      J.set e (q.trans (by rw [b, a])) (tags_hold G k g _ z y z' m) (by exact ⟨rfl, rfl, fun _ => rfl⟩)
    rcases y with _ | y
    · exact ⟨J' _ rfl, .inl m⟩
    dsimp only [id]
    split
    · exact wg_key F ok law (good_steady F ok law _ _ _ _ hz m) fun _ d₃ q => wg_modify (wg_pure ⟨J' _ q, .inl m⟩)
    · exact wg_pure ⟨J' _ rfl, .inl m⟩
  split
  · rename_i n
    refine wg_set (wg_fail ⟨J.set e rfl rfl ⟨rfl, rfl, fun q => ?_⟩, .inr ⟨rfl, rfl, J.ended (List.mem_singleton_self c) fun τ' e' q => ?_⟩⟩)
    · rw [n.1.1] at q; cases q
    · cases e.symm.trans e'; rw [n.1.1] at q; cases q
  · show Wg k g (ite _ _ _) _ _ _
    split
    exacts [wg_hashed F ok law hz go, go _ _ rfl]
omit F ok law hz in
theorem pass_stop (c) : Wg k g (Approvals.act k (.abort c)) d z fun y d' z' => Joint d' s z'.1 ∧ Gated k g s z z' (.inr (.abort c)) y :=
  wg_get (wg_need (fun n => ⟨J, .inr ⟨rfl, rfl, J.ended (List.mem_singleton_self c) fun τ e _ => by simpa using fun q => n ⟨τ, e, q⟩⟩⟩)
    fun _ => wg_pass fun y z' m => ⟨J.same rfl (tags_hold G k g _ z y z' m), .inl m⟩)
omit F ok law hz in
theorem pass_wave (c data) : Wg k g (Approvals.act k (.sign c data)) d z fun y d' z' =>
    Joint d' (s.after k (.inr (.sign c data)) y) z'.1 ∧ Gated k g s z z' (.inr (.sign c data)) y := by
  have no : Joint d (s.after k (.inr (.sign c data)) none) z.1 ∧ Gated k g s z z (.inr (.sign c data)) none :=
    ⟨J, .inr ⟨rfl, rfl, empty_subset _⟩⟩
  unfold Approvals.act
  refine wg_get ?_
  split
  swap; · exact wg_fail no
  rename_i τ _ _ _ _ e
  refine wg_need (fun _ => no) fun q => ?_
  dsimp only
  split_ifs
  on_goal 1 => refine wg_set ?_
  all_goals
    refine wg_bind (wg_pass fun y z' m => ?_)
    rcases tags_hold G k g _ z y z' m with ⟨rfl, t⟩ | ⟨n, x, a, t⟩
    · exact ⟨J.same rfl t, .inl m⟩
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 n
    have b : s.parties[c]? = some x.1 := by rw [J.seats, List.getElem?_map, a]; rfl
    refine wg_modify (wg_pure ⟨?_, .inl m⟩)
    rw [Log.after, b]
    exact J.add rfl t ⟨(J.traces c τ x (Prod.mk.inj e).1 a).1, q.1, fun _ => by simpa using q.2.1⟩
theorem pass_roster (ρ data) : Wg k g (Approvals.act k (.committee ρ data)) d z fun y d' z' =>
    Joint d' s z'.1 ∧ Gated k g s z z' (.inr (.committee ρ data)) y :=
  wg_bind (wg_pass fun y z' m => by
    have t := tags_hold G k g _ z y z' m
    rcases y with _ | y
    · exact ⟨J.same rfl t, .inl m⟩
    · exact wg_hashed F ok law (good_steady F ok law _ _ _ _ hz m) fun _ _ q => wg_modify (wg_pure ⟨J.same q t, .inl m⟩))
omit ok law hz J in
theorem passes_hold : Passes := fun G k g ok law z hz => by
  refine ⟨fun x d s y d' z' J u => ?_, fun a d r z' u => ((still_tested a d rfl).path F ok law hz u).2⟩
  rcases x with w | x
  · by_cases n : ∃ h, w = .restart h
    · obtain ⟨h, rfl⟩ := n
      obtain ⟨e, rfl⟩ := u; cases e
      exact ⟨J.restart rfl _, rfl⟩
    · obtain ⟨e, rfl⟩ := (still_word w (not_exists.1 n) d rfl).path F ok law hz u
      refine ⟨?_, rfl⟩
      cases w <;> first | exact J.same e rfl | exact (n ⟨_, rfl⟩).elim
  cases x
  case start => exact pass_start F ok law hz J _ _ _ _ _ u
  case reply => exact pass_reply F ok law hz J _ _ _ _ _ _ u
  case abort => exact pass_stop J _ _ _ _ u
  case sign => exact pass_wave J _ _ _ _ _ u
  case committee => exact pass_roster F ok law hz J _ _ _ _ _ u
  all_goals
    obtain ⟨y', z₁, m, e, rfl⟩ := u
    cases e
    exact ⟨J.same rfl (tags_hold G k g _ z _ _ m), .inl m⟩
end MoulinHelped.ByteBlame.Road.Gate
