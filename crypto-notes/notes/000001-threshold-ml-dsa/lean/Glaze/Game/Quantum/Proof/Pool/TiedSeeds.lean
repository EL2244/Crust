import Glaze.Game.Quantum.Proof.Pool.TiedCalls
/-! # Seeds that are drawn on the left and read from the layered game on the right -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (Grows oracle toss)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}

/-- Two loops, pass by pass. -/
theorem until_fold {ι Q' σ σ' : Type} {R' : Q' → Type} {h : Host Q R σ} {h' : Host Q' R' σ'} {f : α → ι → Prog Q R α} {f' : β → ι → Prog Q' R' β}
    {Bad : α → Prop} (keep : ∀ a j, Bad a → Leaves Bad (f a j)) {I : α × σ → β × σ' → Prop} {Done : ι → β → Prop} (l : List ι)
    (step : ∀ j ∈ l, ∀ r r', I r r' → Until (Bad ·.1) (fun y y' => I y y' ∧ Done j y'.1 ∧ ∀ j, Done j r'.1 → Done j y'.1)
      (lawWith h (f r.1 j) r.2) (lawWith h' (f' r'.1 j) r'.2)) {r r'} (e : I r r') :
    Until (Bad ·.1) (fun y y' => I y y' ∧ (∀ j ∈ l, Done j y'.1) ∧ ∀ j, Done j r'.1 → Done j y'.1)
      (lawWith h (l.foldlM f r.1) r.2) (lawWith h' (l.foldlM f' r'.1) r'.2) := by
  induction l generalizing r r' with
  | nil => exact .pure fun _ => ⟨e, by simp, fun _ x => x⟩
  | cons j l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, lawWith_seq, lawWith_seq]
    refine (step j (.head _) r r' e).bind (fun a x => lawWith_leaves (leaves_foldlM keep l x) _) fun y y' _ x => ?_
    refine (ih (fun j m => step j (.tail _ m)) x.1).mono fun z z' _ u => ⟨u.1, fun j' m => ?_, fun j' m => u.2.2 j' (x.2.2 j' m)⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [u.2.2 _ x.2.1, u.2.1 j' m]
/-- The clerk has written more points, and nothing else has changed. -/
def More (c c' : Clerk Γ) : Prop := ∃ w sd, c' = { c with written := w, seeds := sd } ∧ Grows c.written w
/-- Keys, values and listed commitments are the same. -/
def Kept (b b' : Bureau Γ) : Prop := b'.K = b.K ∧ b'.value = b.value ∧ b'.listed = b.listed
variable {c c' c'' : Clerk Γ} {b b' : Bureau Γ} {T T' : Tab (Ora₂.Ans (Γ := Γ))} {u u' : Up Γ} {co co' : CoinSt Γ}
  {lo : Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)} {own : Party Γ.ρ → Label Γ → Dig → Prop} {p p' : Seat Γ}
theorem More.refl : More c c := ⟨_, _, rfl, .refl _⟩
theorem More.trans (a : More c c') (e : More c' c'') : More c c'' := by
  obtain ⟨w, sd, rfl, x⟩ := a; obtain ⟨w', sd', rfl, y⟩ := e
  exact ⟨w', sd', rfl, fun z v m => y z v (x z v m)⟩
theorem More.grows (a : More c c') : Grows c.written c'.written := by obtain ⟨w, sd, rfl, x⟩ := a; exact x
theorem More.write (a : More c c') {z} (e : c.written z ≠ none) : c'.written z ≠ none := a.grows.eq e ▸ e
theorem More.later (a : More c c') {value} : Later c value co c' value co := by
  obtain ⟨w, sd, rfl, x⟩ := a; exact { (Later.refl : Later c value co c value co) with written := x }
theorem More.owner (a : More c c') : Owner c' = Owner c := by obtain ⟨w, sd, rfl, -⟩ := a; rfl
theorem More.block (a : More c c') : c'.block = c.block := by obtain ⟨w, sd, rfl, -⟩ := a; rfl
theorem Tossed.more (t : Tossed g k c id p) (a : More c c') : Tossed g k c' id p := by
  have := fun z => a.write (z := z)
  obtain ⟨w, sd, rfl, -⟩ := a
  exact fun e x hx => this _ (t e x hx)
theorem Checked.more (t : Checked c id p) (a : More c c') : Checked c' id p := by
  have := fun z => a.write (z := z)
  obtain ⟨w, sd, rfl, gr⟩ := a
  exact fun e x hx => let ⟨s, y, z⟩ := t e x hx; ⟨s, gr _ _ y, this _ z⟩
theorem Base.more (B : Base g C K k own (u, co, b) c (u', co', T)) (a : More c c') (lists : c'.toLists = b'.toLists) (e : Kept b b')
    (P : Pages c' co T') : Base g C K k own (u, co, b') c' (u', co', T') := by
  have la : Later c b.value co c' b'.value co := e.2.1 ▸ a.later
  obtain ⟨w, sd, rfl, -⟩ := a
  exact B.still la rfl rfl rfl rfl B.board B.joins B.tr B.tr' B.coins B.lam B.fit lists (e.1.trans B.keys) B.key B.pair
    (e.2.1 ▸ e.2.2 ▸ B.marks.congr rfl rfl rfl rfl rfl) P
theorem oracle_under {z : Ora₂ Γ} (e : seedOf z ≠ none) : oracle z = toss (.ask z) := by cases z <;> first | rfl | exact (e rfl).elim
theorem law_fresh {z : Ora₂ Γ} (kind : oracle z = toss (.ask z)) (e : T z = none) :
    lawWith (deskR g C K k D Qa Qs Qr) (given₂ z) (d, (lo, u', co', T), ()) = z.law.map fun v => (v, d, (lo, u', co', update T z (some v)), ()) := by
  rw [law_given, kind, law_tossR, PMF.map_comp]; dsimp only; rw [e]; rfl
/-- Points under seeds are written, and the table holds the same values. -/
structure Filled (c : Clerk Γ) (T : Tab (Ora₂.Ans (Γ := Γ))) (c' : Clerk Γ) (T' : Tab (Ora₂.Ans (Γ := Γ))) : Prop where
  (more : More c c') (under : ∀ z, seedOf z ≠ none → T' z = c'.written z) (rest : ∀ y, seedOf y = none → c'.written y = c.written y ∧ T' y = T y)
theorem fill_copy (lists : c.toLists = b.toLists) (un : ∀ z, seedOf z ≠ none → T z = c.written z) {zs : List (Ora₂ Γ)} (hz : ∀ z ∈ zs, seedOf z ≠ none) :
    Until (·.1.bad) (fun r r' => (r.2 = (d, ()) ∧ r'.1.toLists = r.1.toLists ∧ Kept b r.1 ∧ ∃ T', r'.2 = (d, (lo, u', co', T'), ()) ∧ Filled c T r'.1 T') ∧
        ∀ z ∈ zs, r'.1.written z ≠ none)
      (lawWith (deskG g D) (b.fill 6 zs) (d, ())) (lawWith (deskR g C K k D Qa Qs Qr) (c.copy zs) (d, (lo, u', co', T), ())) := by
  rw [Bureau.fill, if_pos le_rfl, Clerk.copy]
  refine (until_fold (Bad := Bureau.bad) (Done := fun z (c : Clerk Γ) => c.written z ≠ none) (fun a j x => ?_) zs ?_
    (r := (b, d, ())) (r' := (c, d, (lo, u', co', T), ())) ⟨rfl, lists, ⟨rfl, rfl, rfl⟩, T, rfl, .refl, un, fun _ _ => ⟨rfl, rfl⟩⟩).mono fun _ _ _ x => ⟨x.1, x.2.1⟩
  · split_ifs; exacts [Hybrid.leaves_map fun _ => x, x]
  rintro z m ⟨b₁, _⟩ ⟨c₁, _⟩ ⟨rfl, l₁, k₁, T₁, rfl, f₁⟩
  dsimp only at l₁ k₁ f₁ ⊢
  by_cases e : c₁.written z = none
  · rw [if_pos e, if_pos (l₁ ▸ e), lawWith_map, lawWith_map, lawWith_sample, law_fresh (oracle_under (hz z m)) ((f₁.under z (hz z m)).trans e),
      PMF.map_comp, PMF.map_comp]
    have mo (v) : More c₁ { c₁ with toLists := c₁.write z v } := ⟨_, _, rfl, .put (.inl e)⟩
    refine .maps _ fun v _ _ => ⟨⟨rfl, congrArg (Lists.write · z v) l₁, k₁, _, rfl, f₁.more.trans (mo v), fun y hy => ?_, fun y hy => ?_⟩,
      by simp [Lists.write], fun _ => (mo v).write⟩
    · by_cases x : y = z
      · subst x; simp [Lists.write]
      · simpa [Lists.write, update_of_ne x] using f₁.under y hy
    · have x : y ≠ z := fun x => hz z m (x ▸ hy)
      simpa [Lists.write, update_of_ne x] using f₁.rest y hy
  · rw [if_neg e, if_neg (l₁ ▸ e)]
    exact .pure fun _ => ⟨⟨rfl, l₁, k₁, _, rfl, f₁⟩, e, fun _ x => x⟩
theorem Pages.filled (P : Pages c co T) (f : Filled c T c' T') : Pages c' co T' := by
  have w := fun z => f.more.write (z := z)
  obtain ⟨⟨w', sd, rfl, gr⟩, un, re⟩ := f
  exact ⟨un, fun _ _ _ _ _ => (re _ rfl).1.trans (P.pads ..), fun _ _ _ _ _ => (re _ rfl).1.trans (P.checkPad ..),
    fun tr id L s e => let ⟨x, y, z, m, a, v⟩ := P.toss tr id L s ((re _ rfl).1.symm.trans e)
      ⟨x, (re _ rfl).2.trans y, w _ z, m, a, fun l hl n hn => w _ (v l hl n hn)⟩,
    fun tr id L' e => let ⟨L, x, y⟩ := P.tossed tr id L' ((re (.toss tr id L') rfl).2 ▸ e); ⟨L, w _ x, y⟩,
    fun id s L s' e => let ⟨x, y, m, a, v⟩ := P.check id s L s' ((re _ rfl).1.symm.trans e); ⟨x, (re _ rfl).2.trans y, m, a, fun n hn => w _ (v n hn)⟩,
    fun id s L' e => let ⟨L, x, y⟩ := P.checked id s L' ((re (.checkSeed id s L') rfl).2 ▸ e); ⟨L, w _ x, y⟩⟩
/-- A seed is written at `z` and read at `z'`, with the points under it. -/
structure Drew (z z' : {z : Ora₂ Γ // z.Ans = Dig}) (under : Dig → List (Ora₂ Γ)) (c : Clerk Γ) (T : Tab (Ora₂.Ans (Γ := Γ))) (c' : Clerk Γ)
    (T' : Tab (Ora₂.Ans (Γ := Γ))) : Prop where
  (more : More c c') (same : ∀ y, seedOf y ≠ none → T' y = c'.written y)
  (rest : ∀ y, seedOf y = none → y ≠ z.1 → c'.written y = c.written y) (rest' : ∀ y, seedOf y = none → y ≠ z'.1 → T' y = T y)
  seed : ∃ s, c'.written z.1 = some (cast z.2.symm s) ∧ T' z'.1 = some (cast z'.2.symm s) ∧ ∀ y ∈ under s, c'.written y ≠ none
theorem draw_expose {z z' : {z : Ora₂ Γ // z.Ans = Dig}} {under : Dig → List (Ora₂ Γ)} (lists : c.toLists = b.toLists)
    (un : ∀ z, seedOf z ≠ none → T z = c.written z) (hz : seedOf z.1 = none) (hz' : seedOf z'.1 = none) (kind : oracle z'.1 = toss (.ask z'.1))
    (law : z'.1.law = (Common.unif Dig).map (cast z'.2.symm)) (hu : ∀ s, ∀ y ∈ under s, seedOf y ≠ none) (e : c.written z.1 = none) (e' : T z'.1 = none) :
    Until (·.1.bad) (fun r r' => r.2 = (d, ()) ∧ r'.1.toLists = r.1.toLists ∧ Kept b r.1 ∧ ∃ T', r'.2 = (d, (lo, u', co', T'), ()) ∧ Drew z z' under c T r'.1 T')
      (lawWith (deskG g D) (b.draw 6 z under) (d, ())) (lawWith (deskR g C K k D Qa Qs Qr) (c.expose z z' under) (d, (lo, u', co', T), ())) := by
  rw [Bureau.draw, if_pos ⟨by decide, lists ▸ e⟩, Clerk.expose, if_pos e, lawWith_sample_seq, lawWith_seq, law_fresh kind e', law, PMF.map_comp, PMF.bind_map]
  refine .draw _ fun s _ => ?_
  simp only [comp_apply, cast_cast, cast_eq, if_pos (le_refl 6)]
  refine (fill_copy (by rw [lists]) (fun y hy => ?_) (hu s)).mono ?_
  · have a : y ≠ z.1 := fun x => hy (x ▸ hz)
    have a' : y ≠ z'.1 := fun x => hy (x ▸ hz')
    simpa [Lists.write, update_of_ne a, update_of_ne a'] using un y hy
  rintro r r' - ⟨⟨x₁, x₂, x₃, T', x₄, f⟩, x₅⟩
  refine ⟨x₁, x₂, x₃, T', x₄, .trans ⟨_, _, rfl, .put (.inl e)⟩ f.more, f.under, fun y hy n => ?_, fun y hy n => ?_, s, ?_, ?_, x₅⟩
  · simpa [Lists.write, update_of_ne n] using (f.rest y hy).1
  · simpa [update_of_ne n] using (f.rest y hy).2
  · simpa [Lists.write] using (f.rest _ hz).1
  · simpa using (f.rest _ hz').2
section Fresh
variable {value listed} (m : Marks g C (Owner c') c value listed) (N : Γ.ρ.N ≤ 256) (P : Pages c co T)
include m N P
theorem Pages.freshToss {tr L} (a : ∀ l y, L l = some y → Known c (0, id, l) y.2.1 y.2.2) (e : c.written (.toss tr id L) = none) :
    T (.toss tr id (tossIn c id L)) = none := by
  by_contra x
  obtain ⟨L', y, z⟩ := P.tossed tr id _ x
  obtain ⟨sd, y'⟩ := Option.ne_none_iff_exists'.1 y
  refine y ((show L = L' from funext fun l => ?_) ▸ e)
  have := congrFun z l
  unfold tossIn at this
  rcases v : L l with _ | ⟨r, cm, s⟩ <;> rcases w : L' l with _ | ⟨r', cm', s'⟩ <;> simp only [v, w, Option.map_some, Option.map_none, reduceCtorEq] at this
  · rfl
  · obtain ⟨rfl, t⟩ := Prod.mk.inj (Option.some.inj this)
    obtain ⟨rfl, rfl⟩ := m.inj N (a l _ v) ((P.toss _ _ _ _ y').1 l _ w) t
    rfl
theorem Pages.freshCheck {sd L} (a : ∀ l y, L l = some y → Known c (1, id, l) y.1 y.2) (e : c.written (.checkSeed id sd L) = none) :
    T (.checkSeed id sd (checkIn c id L)) = none := by
  by_contra x
  obtain ⟨L', y, z⟩ := P.checked id sd _ x
  obtain ⟨sd', y'⟩ := Option.ne_none_iff_exists'.1 y
  refine y ((show L = L' from funext fun l => ?_) ▸ e)
  have := congrFun z l
  unfold checkIn at this
  rcases v : L l with _ | ⟨cm, s⟩ <;> rcases w : L' l with _ | ⟨cm', s'⟩ <;> simp only [v, w, Option.map_some, Option.map_none, reduceCtorEq] at this
  · rfl
  · obtain ⟨rfl, rfl⟩ := m.inj N (a l _ v) ((P.check _ _ _ _ y').1 l _ w) (Option.some.inj this)
    rfl
end Fresh
theorem Pages.drewToss (P : Pages c co T) {tr L under n} (f : Drew ⟨.toss tr id L, rfl⟩ ⟨.toss tr id (tossIn c id L), rfl⟩ under c T c' T')
    (a : ∀ l y, L l = some y → Known c (0, id, l) y.2.1 y.2.2) (e' : T (.toss tr id (tossIn c id L)) = none) (size : sizeOf' co id = some n)
    (all : ∀ s, .link s ∈ under s ∧ ∀ l, L l ≠ none → ∀ j < n, .tossOut s l j ∈ under s) : Pages c' co T' := by
  have w := fun z => f.more.write (z := z)
  obtain ⟨⟨w', sd, rfl, gr⟩, un, re, re', s, s₁, s₂, s₃⟩ := f
  refine ⟨un, fun _ _ _ _ _ => (re _ rfl (by simp)).trans (P.pads ..), fun _ _ _ _ _ => (re _ rfl (by simp)).trans (P.checkPad ..),
    fun tr' id' L' s' e => ?_, fun tr' id' L' e => ?_,
    fun id s L s' e => let ⟨x, y, m, a, v⟩ := P.check id s L s' ((re _ rfl (by simp)).symm.trans e)
      ⟨x, (re' _ rfl (by simp)).trans y, m, a, fun n hn => w _ (v n hn)⟩,
    fun id s L' e => let ⟨L, x, y⟩ := P.checked id s L' ((re' (.checkSeed id s L') rfl (by simp)) ▸ e); ⟨L, w _ x, y⟩⟩
  · by_cases x : Ora₂.toss tr' id' L' = .toss tr id L
    · cases x
      obtain rfl : s = s' := Option.some.inj (s₁.symm.trans e)
      exact ⟨a, s₂, s₃ _ (all s).1, n, size, fun l hl j hj => s₃ _ ((all s).2 l hl j hj)⟩
    · obtain ⟨x, y, z, m, a, v⟩ := P.toss tr' id' L' s' ((re _ rfl x).symm.trans e)
      exact ⟨x, (re' (.toss tr' id' (tossIn c id' L')) rfl fun h => by
        obtain ⟨rfl, rfl, h'⟩ := Ora₂.toss.inj h; rw [h', e'] at y; cases y).trans y, w _ z, m, a, fun l hl n hn => w _ (v l hl n hn)⟩
  · by_cases x : Ora₂.toss tr' id' L' = .toss tr id (tossIn c id L)
    · cases x; exact ⟨L, by simp [show w' _ = _ from s₁], rfl⟩
    · obtain ⟨L, x, y⟩ := P.tossed tr' id' L' (re' _ rfl x ▸ e); exact ⟨L, w _ x, y⟩
theorem Pages.drewCheck (P : Pages c co T) {sd L under n} (f : Drew ⟨.checkSeed id sd L, rfl⟩ ⟨.checkSeed id sd (checkIn c id L), rfl⟩ under c T c' T')
    (a : ∀ l y, L l = some y → Known c (1, id, l) y.1 y.2) (e' : T (.checkSeed id sd (checkIn c id L)) = none) (size : sizeOf' co id = some n)
    (all : ∀ s, ∀ j < n, .weights s j ∈ under s) : Pages c' co T' := by
  have w := fun z => f.more.write (z := z)
  obtain ⟨⟨w', sd', rfl, gr⟩, un, re, re', s, s₁, s₂, s₃⟩ := f
  refine ⟨un, fun _ _ _ _ _ => (re _ rfl (by simp)).trans (P.pads ..), fun _ _ _ _ _ => (re _ rfl (by simp)).trans (P.checkPad ..),
    fun tr id L s e => let ⟨x, y, z, m, a, v⟩ := P.toss tr id L s ((re _ rfl (by simp)).symm.trans e)
      ⟨x, (re' _ rfl (by simp)).trans y, w _ z, m, a, fun l hl n hn => w _ (v l hl n hn)⟩,
    fun tr id L' e => let ⟨L, x, y⟩ := P.tossed tr id L' ((re' (.toss tr id L') rfl (by simp)) ▸ e); ⟨L, w _ x, y⟩, fun id' t L' s' e => ?_, fun id' t L' e => ?_⟩
  · by_cases x : Ora₂.checkSeed id' t L' = .checkSeed id sd L
    · cases x
      obtain rfl : s = s' := Option.some.inj (s₁.symm.trans e)
      exact ⟨a, s₂, n, size, fun j hj => s₃ _ (all s j hj)⟩
    · obtain ⟨x, y, m, a, v⟩ := P.check id' t L' s' ((re _ rfl x).symm.trans e)
      exact ⟨x, (re' (.checkSeed id' t (checkIn c id' L')) rfl fun h => by
        obtain ⟨rfl, rfl, h'⟩ := Ora₂.checkSeed.inj h; rw [h', e'] at y; cases y).trans y, m, a, fun n hn => w _ (v n hn)⟩
  · by_cases x : Ora₂.checkSeed id' t L' = .checkSeed id sd (checkIn c id L)
    · cases x; exact ⟨L, by simp [show w' _ = _ from s₁], rfl⟩
    · obtain ⟨L, x, y⟩ := P.checked id' t L' (re' _ rfl x ▸ e); exact ⟨L, w _ x, y⟩
end Glaze.Game.Quantum.Pool
