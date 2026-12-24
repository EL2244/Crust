import MoulinHelped.Adaptive.Proof.MorePair
import MoulinHelped.Adaptive.Proof.MoreTop
/-! # The left run up to the fall of j -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {H : Story (Act.Reply (G := G)) IdealSigner.Call.Reply (List KeyState)} {b b₁ : Bool}

theorem not_spoils (e : z₁.w.committed = z.w.committed) : ¬ z.Spoils z₁ := calm (congrArg List.length e).le
theorem goes_move {x : Move G} {r} : Goes (box G g) (machine ω D (.move x) ((z, n), b, who)) l τ (r, (z₁, n₁), b₁, who₁) l₁ ↔
    Goes (box G g) (moveAt ω (z.fallen ∪ D) x z n) l τ ((r, z₁), n₁) l₁ ∧ b₁ = (b || decide (z.Spoils z₁)) ∧ who₁ = who.next z (.move x) z₁ := by
  simp only [machine, told, goes_map]
  constructor
  · rintro ⟨_, ⟨⟨⟨r', z'⟩, n'⟩, h, rfl⟩, e⟩
    cases e; exact ⟨h, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl⟩; exact ⟨_, ⟨_, h, rfl⟩, rfl⟩
theorem Goes.fallen {x r} {y y₁ : Post G} (h : Goes (box G g) (machine ω D x y) l τ (r, y₁) l₁) :
    y.1.1.fallen ⊆ y₁.1.1.fallen ∧ (y₁.2.1 = false → y.2.1 = false) := by
  obtain ⟨flag, falls, -⟩ := machine_falls h
  refine ⟨?_, fun e => Bool.eq_false_iff.2 fun e' => Bool.false_ne_true (e.symm.trans (flag e'))⟩
  rcases falls with e | ⟨i, -, -, e⟩ <;> simp only [Stand.fallen, e]
  · exact subset_rfl
  · rw [List.toFinset_append]; exact subset_union_left
theorem Runs.fallen {u u'} (h : Runs (box G g) (machine ω D) u H u') : u.1.1.1.fallen ⊆ u'.1.1.1.fallen ∧ (u'.1.2.1 = false → u.1.2.1 = false) := by
  induction h with
  | nil => exact ⟨subset_rfl, id⟩
  | cons go _ ih => exact ⟨go.fallen.1.trans ih.1, fun e => go.fallen.2 (ih.2 e)⟩
/-- The forms of a move of the left simulator before the fall of j. -/
inductive Form (g : Oracles) (P : Finset (Party G)) (j : Party G) (ω : ℕ → Coins G) (z : Stand G) (n : Notes G) (l : List KeyState) :
    (x : Act G) → x.Reply → Calls → Stand G → Notes G → List KeyState → Prop
  | move {x : Move G} {r : x.Reply} {τ : Calls} {z₁ : Stand G} {n₁ : Notes G} {l₁ : List KeyState} :
      Goes (box G g) (moveAt ω (insert j P) x z n) l τ ((r, z₁), n₁) l₁ → ¬ z.Spoils z₁ → Form g P j ω z n l (.move x) r τ z₁ n₁ l₁
  | fall {i : Party G} : i ∈ P → z.May i → Form g P j ω z n l (.fall i) (some (z.history i)) [] (z.without i) n l
  | refused {i : Party G} : ¬ z.May i → Form g P j ω z n l (.fall i) none [] z n l
theorem Goes.form {x r} (h : Goes (box G g) (machine ω (insert j P) x ((z, n), false, who)) l τ (r, (z₁, n₁), false, who₁) l₁) (sub : z₁.fallen ⊆ P) :
    Form g P j ω z n l x r τ z₁ n₁ l₁ ∧ who₁ = who.next z x z₁ := by
  have sub₀ := h.fallen.1.trans sub
  cases x with
  | move x =>
    obtain ⟨h, e, e'⟩ := goes_move.1 h
    rw [union_eq_right.2 (sub₀.trans (subset_insert _ _))] at h
    exact ⟨.move h (by simpa using e), e'⟩
  | fall i =>
    by_cases may : z.May i
    swap
    · rw [fall_refused may] at h
      obtain ⟨rfl, e, rfl⟩ := goes_pure.1 h
      cases e; exact ⟨.refused may, rfl⟩
    have hi : i ∈ P := by
      rcases (machine_falls h).2.1 with e | ⟨i', e', -, e⟩
      · obtain ⟨a, go, e'⟩ := goes_map.1 h
        rw [told, answer_fall, if_pos may] at go
        obtain ⟨y, -, rfl⟩ := goes_map.1 go
        obtain rfl : z₁ = y.1.without i := congrArg (·.2.1.1) e'
        exact sub (by rw [Stand.fallen_without]; exact mem_insert_self _ _)
      · cases e'
        exact sub (List.mem_toFinset.2 (e ▸ List.mem_append_right _ (List.mem_singleton_self _)))
    rw [fall_told (mem_insert_of_mem hi) may] at h
    obtain ⟨rfl, e, rfl⟩ := goes_pure.1 h
    cases e; exact ⟨.fall hi may, rfl⟩
theorem Form.neat {x r} (fit : G.Fit) (tidy : z.Tidy) (h : Neat g z) (f : Form g P j ω z n l x r τ z₁ n₁ l₁) : z₁.Tidy ∧ Neat g z₁ ∧ Onward z z₁ := by
  cases f with
  | move go => exact ⟨tidy.step go.steps, move_neat fit tidy h go⟩
  | fall _ may => exact ⟨tidy.without may, fall_neat tidy h _⟩
  | refused => exact ⟨tidy, h, .refl _⟩
theorem Runs.neat (fit : G.Fit) {u u'} (h : Runs (box G g) (machine ω (insert j P)) u H u') (flag : u'.1.2.1 = false) (sub : u'.1.1.1.fallen ⊆ P)
    (tidy : u.1.1.1.Tidy) (neat : Neat g u.1.1.1) : Neat g u'.1.1.1 ∧ Onward u.1.1.1 u'.1.1.1 := by
  induction h with
  | nil => exact ⟨neat, .refl _⟩
  | @cons u x r τ s l H u' go rest ih =>
    obtain ⟨⟨⟨z, n⟩, b, who⟩, l₀⟩ := u
    obtain ⟨⟨z₁, n₁⟩, b₁, who₁⟩ := s
    obtain rfl : b₁ = false := rest.fallen.2 flag
    obtain rfl : b = false := go.fallen.2 rfl
    obtain ⟨t₁, n₁, up⟩ := (go.form (rest.fallen.1.trans sub)).1.neat fit tidy neat
    exact (ih flag sub t₁ n₁).imp_right up.trans

variable (g P j Sx Sp ω) in
/-- What holds of the left run. -/
structure Left (z : Stand G) (n : Notes G) (who : Who G) (l : List KeyState) : Prop where
  inv : Inv g P j Sx (now ω n) z n l
  lane : Lane g Sx Sp ω (insert j P) z n who l
  said : Said g (insert j P) z n l
  every : ∀ S : ℕ → ℕ → Prop, (∀ no k, Six P z no k → S no k) → Inv g P j S (now ω n) z n l
theorem Scope.six' (h : Scope Sx Sp (insert j P) z) (no k : ℕ) (x : Six P z no k) : Sx no k := h.six no k (x.mono (subset_insert j P))
theorem Onward.lasts (h : Onward z zf) (last : zf.fallen = P) : Lasts P z zf := fun b hb out ready =>
  let ⟨b', hb', _, e, r⟩ := (h.ready b hb ready).resolve_left (last ▸ out); ⟨b', hb', e, r⟩
theorem now_next (n : Notes G) : now ω n n.coins.length = ω n.coins.length := by simp [now]
theorem Later.drift (h : Later g Sx w n l n₁ l₁) : Drift g Sx w n n₁ := fun no I hI y hy =>
  let ⟨y₁, h₁, k, _, e, hid⟩ := h.moved no I hI y hy
  ⟨y₁, h₁, k, e, hid.mono fun τ => by unfold highs; split_ifs; exacts [Nat.zero_le _, le_rfl]⟩
theorem Inv.recs (h : Inv g P j Sx ω z n l) : n.moved.length = z.w.committed.length ∧ ∀ (no : ℕ) y, n.moved[no]? = some y → y.k < n.coins.length ∧
    ∀ (no' : ℕ) y', n.moved[no']? = some y' → y'.k = y.k → no' = no := by
  have has {no : ℕ} {y} (hy : n.moved[no]? = some y) : ∃ I, z.w.committed[no]? = some I :=
    ⟨_, List.getElem?_eq_getElem (h.fed.length ▸ (List.getElem?_eq_some_iff.1 hy).1)⟩
  refine ⟨h.fed.length, fun no y hy => ?_⟩
  obtain ⟨I, hI⟩ := has hy
  refine ⟨?_, fun no' y' hy' e => let ⟨_, hI'⟩ := has hy'; same_no h.sane.toTidy h.fed hI hI' hy hy' e⟩
  simpa [h.fed.coins] using (List.idxOf?_eq_some_iff.1 (h.fed.moved no I hI y hy).1).1
/-- The points of j do not move. -/
theorem Pushed.still (h : Pushed (insert j P) z n z₁ n₁) (fit : G.Fit) (bears : G.Bears (insert j P)) (inv : Inv g P j Sx ω z n l)
    (later : Later g Sx z.w n l n₁ l₁) (no : ℕ) (has : ∃ b ∈ z.s.runs, b.party = j ∧ b.own.1 = no ∧ Signs z.w b) : z₁.s.sharesOf no j = z.s.sharesOf no j := by
  obtain ⟨b, hb, rfl, rfl, -⟩ := id has
  obtain ⟨I, hI, -, seat, -⟩ := (inv.live b hb).home
  obtain ⟨y, hy⟩ : ∃ y, n.moved[b.own.1]? = some y := ⟨_, List.getElem?_eq_getElem (inv.fed.length ▸ (List.getElem?_eq_some_iff.1 hI).1)⟩
  obtain ⟨y₁, h₁, -, -, -, hid⟩ := later.moved _ I hI y hy
  rw [h _ _ has I hI y hy y₁ h₁]
  rcases mem_union.1 seat with hs | hr
  · have ok := committed_ok inv.sane.toTidy (List.mem_of_getElem? hI)
    rw [zeroOn_of_mem fit bears (mem_insert_self _ _) (ok.1 (@Task.holders_subset (Bad.of P) G _ _ hs)), zero_smul, add_zero]
  · have e : highs Sx l I.1.1 b.own.1 = fun _ => 3 := by
      funext τ
      generalize I.1.1 = t at hr
      cases t <;> first | cases hr | exact ite_self _
    rw [e] at hid
    rw [hid.eq_zero, smul_zero, add_zero]
theorem drift_refl : Drift g Sx w n n := fun _ _ _ y hy => ⟨y, hy, rfl, by rw [sub_self, sub_self], by rw [sub_self]; exact .zero⟩
theorem Keeps.refl : Keeps g Sx j z n who l z n who l :=
  ⟨.refl _, List.prefix_rfl, fun _ _ _ => rfl, fun _ _ => id, drift_refl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem Keeps.trans {n₂ who₂ l₂} (h : Keeps g Sx j z n who l z₁ n₁ who₁ l₁) (h' : Keeps g Sx j z₁ n₁ who₁ l₁ z₂ n₂ who₂ l₂) :
    Keeps g Sx j z n who l z₂ n₂ who₂ l₂ := by
  refine ⟨h.onward.trans h'.onward, h.passed.trans h'.passed, fun d i m => (h'.sent d i ((h.onward.marks.map _).subset m)).trans (h.sent d i m),
    fun d i e => h'.first d i (h.first d i e), fun no I hI y hy => ?_, fun C hC k lt => (h'.base C (h.onward.crowds.subset hC) k lt).trans (h.base C hC k lt),
    fun no ⟨b, hb, e⟩ => (h'.points no ?_).trans (h.points no ⟨b, hb, e⟩)⟩
  · obtain ⟨y₁, h₁, k₁, e₁, d₁⟩ := h.drift no I hI y hy
    obtain ⟨m, e⟩ := h.passed
    obtain ⟨y₂, h₂, k₂, e₂, d₂⟩ := h'.drift no I (by rw [← e, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hI).1]; exact hI) y₁ h₁
    refine ⟨y₂, h₂, k₂.trans k₁, by rw [← sub_add_sub_cancel _ y₁.secret, e₁, e₂, sub_add_sub_cancel], ?_⟩
    have := d₂.add d₁
    rwa [sub_add_sub_cancel] at this
  · obtain ⟨b₁, hb₁, p, o, pre, -⟩ := h.onward.runs b hb
    obtain ⟨C, hC, wave⟩ := e.2.2
    exact ⟨b₁, hb₁, p.trans e.1, o.trans e.2.1, C, o ▸ prefix_at h.onward.crowds hC, @Crowd.Wave.of_pre noBad _ _ _ _ wave pre⟩
/-- All that one move of the left run gives. -/
theorem Form.left {x r} (fit : G.Fit) (bears : G.Bears (insert j P)) (h : Left g P j Sx Sp ω z n who l) (f : Form g P j ω z n l x r τ z₁ n₁ l₁)
    (scope : Scope Sx Sp (insert j P) z₁) : Left g P j Sx Sp ω z₁ n₁ (who.next z x z₁) l₁ ∧ Keeps g Sx j z n who l z₁ n₁ (who.next z x z₁) l₁ ∧
      ∀ zf nf, Toward g P Sx zf nf z₁ n₁ l₁ → Toward g P Sx zf nf z n l := by
  have up := (f.neat fit h.lane.tidy h.lane.neat).2.2
  have every (S : ℕ → ℕ → Prop) (six : ∀ no k, Six P z₁ no k → S no k) := h.every S fun no k x => six no k (x.on up)
  cases f with
  | refused =>
    rw [h.lane.drawn.next h.lane.neat _ rfl]
    exact ⟨h, .refl, fun _ _ => id⟩
  | fall hi may =>
    obtain ⟨lane, e, shares, said⟩ := fall_lane h.lane (mem_insert_of_mem hi) may
    rw [e]
    exact ⟨⟨fall_left fit h.inv hi may, lane, said h.said, fun S six => fall_left fit (every S six) hi may⟩, ⟨up, List.prefix_rfl, fun _ _ _ => rfl, fun _ _ => id, drift_refl, fun _ _ _ _ => rfl,
      fun no _ => shares no j⟩, fun _ _ => Toward.fall h.inv hi⟩
  | @move x _ _ _ _ _ go ok =>
    have go' := moveAt_congr (ω₁ := now ω n) x (now_next n) ▸ go
    have passed := (h.lane.tidy.grows go.steps).passed
    by_cases old : Four x
    · obtain ⟨t, rfl⟩ := four_turn old
      obtain ⟨lane, -, ew, moved, hb, -, -, sent, first, said⟩ := turn_lane fit bears subset_rfl h.lane go scope
      obtain ⟨inv, later, pushed⟩ := turn_left fit h.inv h.lane.neat go' (fun k => (lane.drawn.shorn k).trans (h.lane.drawn.shorn k).symm) (ew ▸ lane.coins)
      exact ⟨⟨inv, lane, said h.said, fun S six => (turn_left fit (every S six) h.lane.neat go'
          (fun k => (lane.drawn.shorn k).trans (h.lane.drawn.shorn k).symm) (ew ▸ lane.coins)).1⟩, ⟨up, passed, sent, first, later.drift, fun C _ k _ => by rw [base, hb]; rfl, pushed.still fit bears h.inv later⟩,
        fun _ _ => Toward.back fit h.inv go.steps later⟩
    · obtain ⟨inv, later, pushed, calls⟩ := old_left old fit bears h.inv h.lane.neat go' ok scope.six'
      have framed := old_framed old go
      obtain ⟨lane, same, e, hb, said⟩ := old_lane fit bears subset_rfl h.lane go scope framed (go.count h.lane.drawn.length) later.drift inv.recs calls
      rw [e]
      exact ⟨⟨same ▸ inv, lane, said pushed h.said, fun S six => same ▸ (old_left old fit bears (every S six) h.lane.neat go' ok six).1⟩, ⟨up, passed, fun d i _ => by rw [framed.notes.2.1], fun _ _ => id, later.drift, hb,
        pushed.still fit bears h.inv later⟩, fun _ _ => Toward.back fit h.inv go.steps later⟩
theorem Runs.left (fit : G.Fit) (bears : G.Bears (insert j P)) {u u'} (h : Runs (box G g) (machine ω (insert j P)) u H u')
    (flag : u'.1.2.1 = false) (sub : u'.1.1.1.fallen ⊆ P) (scope : Scope Sx Sp (insert j P) u'.1.1.1) (left : Left g P j Sx Sp ω u.1.1.1 u.1.1.2 u.1.2.2 u.2) :
    Left g P j Sx Sp ω u'.1.1.1 u'.1.1.2 u'.1.2.2 u'.2 ∧ Keeps g Sx j u.1.1.1 u.1.1.2 u.1.2.2 u.2 u'.1.1.1 u'.1.1.2 u'.1.2.2 u'.2 ∧
      Toward g P Sx u'.1.1.1 u'.1.1.2 u.1.1.1 u.1.1.2 u.2 := by
  induction h with
  | nil => exact ⟨left, .refl, toward_self⟩
  | @cons u x r τ s l H u' go rest ih =>
    obtain ⟨⟨⟨z, n⟩, b, who⟩, l₀⟩ := u
    obtain ⟨⟨z₁, n₁⟩, b₁, who₁⟩ := s
    obtain rfl : b₁ = false := rest.fallen.2 flag
    obtain rfl : b = false := go.fallen.2 rfl
    obtain ⟨f, rfl⟩ := go.form (rest.fallen.1.trans sub)
    obtain ⟨t₁, neat₁, -⟩ := f.neat fit left.lane.tidy left.lane.neat
    obtain ⟨left₁, keeps, back⟩ := f.left fit bears left (scope.back (rest.neat fit flag sub t₁ neat₁).2)
    obtain ⟨last, keeps', toward⟩ := ih flag sub scope left₁
    exact ⟨last, keeps.trans keeps', back _ _ toward⟩
end MoulinHelped.Adaptive.More
