import MoulinHelped.Counted.Proof.Coordinator.HubRep
import MoulinHelped.Counted.Proof.Coordinator.JudgeCalls
import MoulinHelped.Counted.Proof.Programs.GameLLate
open Common Cost MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {X Y Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {φ : Fees} {v w u : Val}
  {c c' c'' : Code} {m m' m'' n j β π : ℕ}

def nest : ℕ → Val → Val | 0, w => w | n + 1, w => pair w.fst (nest n w.snd)
def nestCode : ℕ → Code | 0 => .id | n + 1 => .pair .fst (.comp (nestCode n) .snd)
theorem run_nest : ∀ (n : ℕ) (w : Val), run E (nestCode n) w = pure (nest n w, 4 * n + 1)
  | 0, _ => rfl
  | n + 1, w => by
    simp only [nestCode, run]; show ((run E (nestCode n) w.snd).bind _).bind _ = _; rw [run_nest n]
    exact congrArg Prog.ret (Prod.ext rfl (by simp; omega))
instance : Sized (nestCode n) (4 * n + 1) := ⟨by
  induction n with
  | zero => exact le_rfl
  | succ i ih => simp [nestCode, Code.size]; omega⟩
theorem evOpen (n : ℕ) {x : X} {r : _root_.Cost.Rep X} (h : Ev E (nest n w) x r c m) : Ev E w x r (.comp c (nestCode n)) (m + (4 * n + 1) + 1) :=
  evAfter h (run_nest n w)
theorem exOpen (n : ℕ) {p : Prog Q R X} {r : _root_.Cost.Rep X} (h : _root_.Cost.Ex E δ J (nest n w) p r c m) :
    _root_.Cost.Ex E δ J w p r (.comp c (nestCode n)) (m + (4 * n + 1) + 1) := h.after (run_nest n w)
def setAt : ℕ → Val → Val → Val | 0, w, x => pair x w.snd | i + 1, w, x => pair w.fst (setAt i w.snd x)
def setCode : ℕ → Code
  | 0 => .pair .snd (.comp .snd .fst) | i + 1 => .pair (.comp .fst .fst) (.comp (setCode i) (.pair (.comp .snd .fst) .snd))
theorem run_set : ∀ (i : ℕ) (w x : Val), run E (setCode i) (pair w x) = pure (setAt i w x, 10 * i + 5)
  | 0, _, _ => rfl
  | i + 1, w, x => by
    simp only [setCode, run]; show ((run E (setCode i) (pair w.snd x)).bind _).bind _ = _; rw [run_set i]
    exact congrArg Prog.ret (Prod.ext rfl (by simp; omega))
instance : Sized (setCode n) (10 * n + 5) := ⟨by
  induction n with
  | zero => exact le_rfl
  | succ i ih => simp [setCode, Code.size]; omega⟩
theorem evSet (i : ℕ) {x x' : X} {y : Y} {r r₁ : _root_.Cost.Rep X} {r' : _root_.Cost.Rep Y} (h : Ev E v x r c m) (h' : Ev E v y r' c' m')
    (e : ∀ w u, r x w → r' y u → r₁ x' (setAt i w u)) : Ev E v x' r₁ (.comp (setCode i) (.pair c c')) (m + m' + 1 + (10 * i + 5) + 1) :=
  (h.two h').comp fun _ ⟨w, u, g, p, q⟩ => ⟨_, _, g ▸ run_set i w u, e w u p q, le_rfl⟩
theorem setHead {Z : Type} {x x' : X} {y : Z} {r : _root_.Cost.Rep X} {s : _root_.Cost.Rep Z} (q : r x' u) (h : _root_.Cost.both r s (x, y) w) : _root_.Cost.both r s (x', y) (setAt 0 w u) := ⟨q, h.2⟩
theorem setTail {Z : Type} {x : X} {y y' : Z} {r : _root_.Cost.Rep X} {s : _root_.Cost.Rep Z} {i : ℕ} (q : s y w.snd → s y' (setAt i w.snd u)) (h : _root_.Cost.both r s (x, y) w) :
    _root_.Cost.both r s (x, y') (setAt (i + 1) w u) := ⟨h.1, q h.2⟩

variable (k) in
def Builds (s : ℕ) (r : ℕ → ℕ → _root_.Cost.Rep X) (f : X → Y) (r' : ℕ → ℕ → X → _root_.Cost.Rep Y) (P : Programs.Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] j x w, r β j x w → Ev E w (f x) (r' β j x) c (P.pure β π)
variable (k) in
def Plans (s : ℕ) (r : ℕ → ℕ → _root_.Cost.Rep X) (f : X → Acts G Y) (r' : ℕ → ℕ → X → _root_.Cost.Rep Y) (P : Programs.Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ j x w, r β j x w → _root_.Cost.Ex E δ (wiredPort β φ) w (f x) (r' β j x) c (P.at β π φ)
section
variable {s : ℕ} {r : ℕ → ℕ → _root_.Cost.Rep X} {r' : ℕ → ℕ → X → _root_.Cost.Rep Y} {P : Programs.Poly} [Lends E G k β π]
theorem Builds.call {f : X → Y} (H : Builds k s r f r' P) (x : X) {r₀ : _root_.Cost.Rep X} (h : Ev E v x r₀ c m)
    (e : ∀ w, r₀ x w → r β j x w := by exact fun _ g => g) :
    Ev E v (f x) (r' β j x) (.comp (Made.code H) c) (m + P.pure β π + 1) := h.comp fun w g => Made.spec H E β π j x w (e w g)
theorem Plans.call {f : X → Acts G Y} (H : Plans k s r f r' P) (x : X) {r₀ : _root_.Cost.Rep X} (h : Ev E v x r₀ c m)
    (e : ∀ w, r₀ x w → r β j x w := by exact fun _ g => g) :
    _root_.Cost.Ex E δ (wiredPort β φ) v (f x) (r' β j x) (.comp (Made.code H) c) (m + P.at β π φ + 1) :=
  Ex.from h fun w g => Made.spec H E β π δ φ j x w (e w g)
omit [Lends E G k β π] in
instance {f : X → Y} {H : Builds k s r f r' P} : Sized (Made.code H) s := ⟨H.choose_spec.2⟩
omit [Lends E G k β π] in
instance {f : X → Acts G Y} {H : Plans k s r f r' P} : Sized (Made.code H) s := ⟨H.choose_spec.2⟩
end

section
variable {x : Life G} [h : Ev E v x (life β j) c m]
instance : Ev E v x.a.key record (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1.1
instance : Ev E v x.K (upto 32) (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.1.2.1
instance : Ev E v x.a.committee (sized β) (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.1.2.2.1
instance : Ev E v x.a.name (sized β) (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u => u.1.2.2.2.1
end
variable {b : Turn G}
section
variable [h : Ev E v b (turn β j) c m]
instance : Ev E v b.c (life β j) (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1
instance : Ev E v b.n left (.comp (.comp .fst (placeCode 1)) c) (m + 5 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2.1.1, le_rfl⟩
instance : Ev E v b.T (keptBy b.home (b.i :: b.W)) (.comp (.comp .snd (placeCode 1)) c) (m + 5 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2.1.2, le_rfl⟩
instance : Ev E v b.p (planner b.home) (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.2.2.1
instance : Ev E v (b.i :: b.W) (seatsOn b.home 128) (.comp (.comp (.comp .snd .snd) (.comp .snd .snd)) c) (m + 7 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2.2.2.2.1, le_rfl⟩
instance : Ev E v b.i cnt (.comp (placeCode 4) c) (m + 10) := h.place 4 fun _ u => u.2.2.2.2.1.1.2.2.1
instance : Ev E v b.S (seatsOn b.home 128) (.comp (.comp .fst (placeCode 3)) c) (m + 9 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2.2.2.1.1.1, le_rfl⟩
instance : Ev E v b.size.slots (upto 63) (.comp (.comp (placeCode 1) (placeCode 3)) c) (m + 11 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2.2.2.1.1.2.1, le_rfl⟩
instance : Ev E v b.size.holderCount (upto 128) (.comp (.comp (.comp .snd .snd) (placeCode 3)) c) (m + 11 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2.2.2.1.1.2.2, le_rfl⟩
end
theorem turn.wide (h : turn β j b w) : 2 ^ 30 ≤ β := le_trans (Nat.le_add_left ..) h.1.2.2
theorem turn.sorted (h : turn β j b w) : b.S.toFinset.sort (· ≤ ·) = b.S := sort_eq_of h.2.2.2.1.2.1 (by simp)
theorem turn.olds (h : turn β j b w) : b.task.partyList = b.S := h.sorted
theorem turn.holders (h : turn β j b w) : (b.i :: b.W).toFinset.sort (· ≤ ·) = b.i :: b.W := sort_eq_of h.2.2.2.2.2.1 (by simp)
theorem turn.tries (h : turn β j b w) : 4 ≤ b.K ∧ b.K ≤ 32 ∧ 4 ∣ b.K := by
  have := h.1.1.2.1.2; have := h.1.2.1; unfold Turn.K; split_ifs <;> simp_all
theorem turn.first (h : turn β j b w) : b.i ∈ b.S := h.2.2.2.1.2.2.1.subset (by simp)
theorem turn.ok (h : turn β j b w) : b.task.Ok := by
  have e : #b.S.toFinset = b.S.length := List.toFinset_card_of_nodup (h.2.2.2.1.2.1.imp ne_of_lt)
  have e₀ : G.minBatch b.home ≤ (b.i :: b.W).length := h.2.2.2.2.2.2.1
  have e₁ : (b.i :: b.W).length ≤ b.S.length := h.2.2.2.1.2.2.1.length_le
  refine ⟨fun i e => h.2.2.2.1.1.1.2 i (List.mem_toFinset.1 e), ⟨b.i, List.mem_toFinset.2 h.first⟩,
    ⟨e ▸ e₀.trans e₁, h.2.1.2.2.1, h.2.1.2.2.2.trans (image_subset_image fun j q =>
      List.mem_toFinset.2 (h.2.2.2.1.2.2.1.subset (List.mem_toFinset.1 q)))⟩,
    h.tries.1, h.tries.2.1, h.tries.2.2, h.2.2.2.1.2.2.2.imp (fun g => ⟨g.1, g.2.1⟩) fun g => ⟨g.1, e ▸ g.2.1, ?_, ?_⟩⟩
  exacts [e₀.trans_eq g.2.2.symm, e ▸ g.2.2.trans_le e₁]
theorem holders_front {W R : List (Party G)} {K : Finset (Party G)} (s : (W ++ R).Pairwise (· < ·)) (e : K ⊆ W.toFinset) :
    K ∪ ((((W ++ R).toFinset \ K).sort (· ≤ ·)).take (W.length - #K)).toFinset = W.toFinset := by
  have n : W.Nodup := (s.sublist (List.sublist_append_left ..)).imp ne_of_lt
  have l : (W.filter (· ∉ K)).length = W.length - #K := by
    rw [← List.toFinset_card_of_nodup (n.filter _), ← List.toFinset_card_of_nodup n, ← card_sdiff_of_subset e]
    congr 1; ext; simp
  rw [sort_eq_of (l := (W ++ R).filter (· ∉ K)) (s.filter _) (by simp; tauto), List.filter_append, List.take_left' l]
  ext j; simpa using ⟨fun q => q.elim (fun q => by simpa using e q) (·.1), fun q => by tauto⟩
theorem turn.after [Programs.Fair G] (h : turn β j b w) : b.task.afterCommit = .batch (b.i :: b.W).toFinset b.c.a.key ⟨b.K, 0, 0, b.T⟩ := by
  have inS := h.2.2.2.1.1.1.2; have up := h.2.2.2.1.2.1; have T := h.2.1.2.2.2; have inW := h.2.2.2.2.1.2
  have s := h.sorted; have p := h.2.2.2.1.2.2.1; have q := h.2.2.2.1.2.2.2
  unfold Turn.task Turn.size Turn.S at *
  generalize b.widened = y at *
  obtain ⟨S, _ | n, a⟩ := y
  · obtain ⟨-, rfl, rfl⟩ := q.resolve_right fun g => absurd g.1 (by simp); rfl
  · obtain ⟨-, -, rfl⟩ := q.resolve_left fun g => absurd g.1 (by simp)
    obtain ⟨R, rfl⟩ := p
    refine congrArg (Task.batch · _ _) (holders_front up fun j q => ?_)
    obtain ⟨q, q'⟩ := mem_filter.1 q
    obtain ⟨i, g, g'⟩ := mem_image.1 (T q')
    exact ((Fair.ok (G := G)).2 b.home).1.injOn (inW i (List.mem_toFinset.1 g)) (inS j (List.mem_toFinset.1 q)) g' ▸ g
theorem turn.afterOk [Programs.Fair G] (h : turn β j b w) : b.task.afterCommit.Ok := by
  rw [h.after]
  exact ⟨fun i e => h.2.2.2.2.1.2 i (List.mem_toFinset.1 e), ⟨b.i, by simp [Task.parties]⟩,
    ⟨h.2.2.2.2.2.2.1.trans_eq (List.toFinset_card_of_nodup (h.2.2.2.2.2.1.imp ne_of_lt)).symm, h.2.1.2.2⟩, h.tries.1, h.tries.2.1, h.tries.2.2, .inl ⟨rfl, rfl⟩⟩
theorem turn.seat (h : turn β j b w) : b.i ∈ seats b.task := mem_seats.2 (mem_union_left _ (List.mem_toFinset.2 h.first))
theorem turn.signer [Programs.Fair G] (h : turn β j b w) : b.i ∈ seats b.task.afterCommit := by rw [h.after]; simp [mem_seats, Task.parties]

variable {l : Link G} {t : Task G}
instance (priority := 900) [h : Ev E v l (along β b t) c m] : Ev E v l (Wire.wl β) c m := h.as fun _ u => u.1.1.1
theorem evTask (h : Ev E v l (along β b t) c m) : Ev E v t task (.comp (placeCode 1) c) (m + 4) :=
  h.place 1 fun _ u => u.1.2 ▸ u.1.1.1.1.2.1
theorem along.seat (h : along β b t l w) : b.i ∈ seats t := h.2.2
theorem evOnLink {x : X} {r : ℕ → Task G → _root_.Cost.Rep X} (h : Ev E v l (along β b t) c m) (h' : Ev E v x (r β t) c' m') :
    Ev E v (l, x) (onLink r β) (.pair c c') (m + m' + 1) := (ev_pair h h').as fun _ u => ⟨u.1.1.1, by rw [show l.task = _ from u.1.1.2]; exact u.2⟩
theorem evLive {x : ℕ} (h : Ev E v l (along β b t) c m) (h' : Ev E v x (upto 32) c' m') :
    Ev E v { l with live := x } (along β b t) (.comp (setCode 17) (.pair c c')) (m + m' + 1 + (10 * 17 + 5) + 1) :=
  evSet 17 h h' fun _ _ p q => ⟨⟨⟨⟨by
    have := p.1.1.1.1; revert this; unfold Wire.linkParts; iterate 17 apply setTail
    exact setHead q, p.1.1.1.2⟩, p.1.1.2⟩, p.1.2⟩, p.2⟩
theorem evTaken {x : ℕ} (h : Ev E v l (along β b t) c m) (h' : Ev E v x (upto 32) c' m') :
    Ev E v { l with taken := x } (along β b t) (.comp (setCode 18) (.pair c c')) (m + m' + 1 + (10 * 18 + 5) + 1) :=
  evSet 18 h h' fun _ _ p q => ⟨⟨⟨⟨by
    have := p.1.1.1.1; revert this; unfold Wire.linkParts; iterate 18 apply setTail
    exact setHead q, p.1.1.1.2⟩, p.1.1.2⟩, p.1.2⟩, p.2⟩
theorem evDg {x : Bytes} (h : Ev E v l (along β b t) c m) (h' : Ev E v x dig c' m') :
    Ev E v { l with digest := x } (along β b t) (.comp (setCode 8) (.pair c c')) (m + m' + 1 + (10 * 8 + 5) + 1) :=
  evSet 8 h h' fun _ _ p q => ⟨⟨⟨⟨by
    have := p.1.1.1.1; revert this; unfold Wire.linkParts; iterate 8 apply setTail
    exact setHead q, p.1.1.1.2⟩, p.1.1.2⟩, p.1.2⟩, p.2⟩
theorem evStart {x : ℕ} (h : Ev E v l (along β b t) c m) (h' : Ev E v x cnt c' m') :
    Ev E v { l with start := x } (along β b t) (.comp (setCode 15) (.pair c c')) (m + m' + 1 + (10 * 15 + 5) + 1) :=
  evSet 15 h h' fun _ _ p q => ⟨⟨⟨⟨by
    have := p.1.1.1.1; revert this; unfold Wire.linkParts; iterate 15 apply setTail
    exact setHead q, p.1.1.1.2⟩, p.1.1.2⟩, p.1.2⟩, p.2⟩
theorem evTries {x : ℕ} (e : 0 < l.n) (h : Ev E v l (along β b t) c m) (h' : Ev E v x (upto 32) c' m') :
    Ev E v { l with attempts := x } (along β b t) (.comp (setCode 16) (.pair c c')) (m + m' + 1 + (10 * 16 + 5) + 1) :=
  evSet 16 h h' fun _ _ p q => ⟨⟨⟨⟨by
    have := p.1.1.1.1; revert this; unfold Wire.linkParts; iterate 16 apply setTail
    exact setHead q, p.1.1.1.2.1, fun g => absurd g e.ne', p.1.1.1.2.2.2⟩, p.1.1.2⟩, p.1.2⟩, p.2⟩
theorem evKind {x : Bool} (h : Ev E v l (along β b t) c m) (h' : Ev E v x flag c' m') :
    Ev E v { l with fast := x } (along β b t) (.comp (setCode 23) (.pair c c')) (m + m' + 1 + (10 * 23 + 5) + 1) :=
  evSet 23 h h' fun _ _ p q => ⟨⟨⟨⟨by
    have := p.1.1.1.1; revert this; unfold Wire.linkParts; iterate 23 apply setTail
    exact setHead q, p.1.1.1.2⟩, p.1.1.2⟩, p.1.2⟩, p.2⟩

theorem lifeAt_eq (x : Life G) (n p) : lifeAt x n p = if n = 0 then .done (x.a.key, p, x.failed, x.rids) else .pick x (n - 1) p := by
  cases n <;> rfl
theorem evResult {x : Life G} {p : Selector G} (h : Ev E v x (life β j) c m) (h' : Ev E v p (planner x.a.key.committee) c' m') :
    Ev E v (x.a.key, p, x.failed, x.rids) (result j) (.comp (.pair (.comp .fst .fst) (.pair .snd (.comp (.comp .snd .snd)
      (.comp (.comp .snd .snd) .fst)))) (.pair c c')) (m + m' + 1 + 15 + 1) :=
  use2 h h' fun _ _ p q => ⟨_, _, rfl, ⟨p.1.1, q, p.1.2.2.2.2⟩, le_rfl⟩
variable (k)
theorem lifeAt_builds : Builds k 128 (fun β j (x : Life G × ℕ × Selector G) => _root_.Cost.both (life β j) (_root_.Cost.both left (planner x.1.a.key.committee)) x)
    (fun x => lifeAt x.1 x.2.1 x.2.2) (fun β j _ => stage β j) ⟨2 ^ 11, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ j x w h => ?_, ?_⟩
  · obtain ⟨x, n, p⟩ := x; dsimp only at h ⊢
    have : Has _ x w.fst := ⟨h.1⟩; have : Has _ n w.snd.fst := ⟨h.2.1⟩; have : Has _ p w.snd.snd := ⟨h.2.2⟩
    apply Ev.le
    · apply evOpen 2; simp only [nest, lifeAt_eq]
      exact Safe.evIte Ev.wantCode (fun _ => (evResult (ev x) (ev p)).tag 5 fun _ u => ⟨rfl, u⟩) fun _ =>
        (ev_pair (ev x) (ev_pair (Ev.within (Ev.wantCode (e := n - 1)) le_rfl) (ev p))).tag 1 fun _ u => ⟨rfl, u⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem grow_made : Made 256 fun c => ∀ (G : Setup) E β j (b : Turn G) y r wb wy wr, turn β j b wb → maybe (found b.home) y wy →
    many dig 1 r wr → Ev E (pair wb (pair wy wr)) (b.life y r) (life β (j + 1)) c 256 :=
  ⟨_, fun G E β j b y r wb wy wr h h' h'' => by
    have : Has _ b wb := ⟨h⟩
    have S (y : Finding G) (q : found b.home y wy.snd) : Ev E (pair wb (pair wy wr)) (b.blamed y, y) (_root_.Cost.both (seatsOn b.home 128) (found b.home)) _ _ :=
      have Y : Ev E (pair wb (pair wy wr)) y (found b.home) (.comp .snd (.comp .fst .snd)) 5 := ⟨_, _, rfl, q, le_rfl⟩
      ev_pair ((Y.place (y := y.misfit) (r' := maybe (table vals)) 3 (by rintro _ ⟨_, _, _, _, rfl, g⟩; exact g.2.2.2.2)).branch (p := y.misfit.isSome)
        (fun u g => by cases e : y.misfit <;> rw [e] at g; exacts [by simpa [maybe] using g, by simp; rintro rfl; simpa [Val.fst] using g.1])
        (fun e => by rw [Turn.blamed, if_pos e]; exact ev (b.i :: b.W)) fun e => by rw [Turn.blamed, if_neg e]; exact ev b.S) Y
    have A : Ev E (pair wb (pair wy wr)) (b.life y r).failed.reverse (failures (j + 1) b.home) _ _ :=
      Ev.branch (p := y.isSome) (t := ()) (rt := same wy) (c := .comp .fst .snd) (m := 3) (m' := 60) (m'' := 13) ⟨_, _, rfl, rfl, le_rfl⟩
        (by rintro _ rfl; cases y; exacts [by simpa [maybe] using h', by simp; rintro rfl; simpa [Val.fst] using h'.1])
        (fun e => by
          obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 e
          rw [show (b.life (some y) r).failed.reverse = (b.blamed y, y) :: b.c.failed.reverse by simp [Turn.life]]
          exact (((S y h'.2).two (c' := .comp (placeCode 4) (.comp .fst .fst)) (m' := 13) ⟨_, _, rfl, h.1.1.2.2.2.2.1, le_rfl⟩).as
            fun _ ⟨_, _, g, p, q⟩ => g ▸ many.cons p q).le (by decide))
        (c'' := .comp (placeCode 4) (.comp .fst .fst)) fun e => by
          obtain rfl := Option.not_isSome_iff_eq_none.1 e
          exact ⟨_, _, rfl, by
            rw [show (b.life none r).failed.reverse = b.c.failed.reverse by simp [Turn.life]]
            exact (life.mono h.1 (Nat.le_succ j)).1.2.2.2.2.1, by decide⟩
    have B : Ev E (pair wb (pair wy wr)) (b.life y r).rids.reverse (many dig (j + 1)) _ _ :=
      Ev.branch (p := r ≠ []) (t := ()) (rt := same wr) (c := .comp .snd .snd) (m := 3) (m' := 26) (m'' := 15) ⟨_, _, rfl, rfl, le_rfl⟩
        (by rintro _ rfl; cases r; exacts [by simpa using many_nil.1 h'', by obtain ⟨_, _, rfl, -⟩ := h''.split; simp])
        (c' := .pair (.comp .fst (.comp .snd .snd)) (.comp .snd (.comp (.comp (.comp .snd .snd) (.comp .snd .snd)) (.comp .fst .fst))))
        (fun e => by
          obtain ⟨x, rfl⟩ : ∃ x, r = [x] := by
            rcases r with _ | ⟨x, _ | _⟩
            exacts [absurd rfl e, ⟨x, rfl⟩, absurd h''.1 (by simp)]
          exact ⟨_, _, rfl, by
            rw [show (b.life y [x]).rids.reverse = x :: b.c.rids.reverse by simp [Turn.life]]
            exact many.cons h''.2.2.1 h.1.1.2.2.2.2.2, by decide⟩)
        (c'' := .comp .snd (.comp (.comp (.comp .snd .snd) (.comp .snd .snd)) (.comp .fst .fst))) fun e => by
          obtain rfl := not_not.1 e
          exact ⟨_, _, rfl, by
            rw [show (b.life y []).rids.reverse = b.c.rids.reverse by simp [Turn.life]]
            exact (life.mono h.1 (Nat.le_succ j)).1.2.2.2.2.2, by decide⟩
    exact ((ev_pair (ev b.c.a.key) (ev_pair (ev b.c.K) (ev_pair (ev b.c.a.committee) (ev_pair (ev b.c.a.name) (ev_pair A B))))).as
      fun _ u => ⟨u, h.1.2⟩).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem over_builds : Builds k (2 ^ 19) (fun β j (x : Turn G × Option (Finding G) × Bool × List Bytes) =>
      _root_.Cost.both (turn β j) (_root_.Cost.both (maybe (found x.1.home)) (_root_.Cost.both flag (many dig 1))) x)
    (fun x => overAt x.1 x.2.1 x.2.2.1 x.2.2.2) (fun β j _ => stage β (j + 1)) ⟨2 ^ 49 + 2 ^ 46 + 2 ^ 13, 0, 0, 2 ^ 10, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ j x w h => ?_, ?_⟩
  · obtain ⟨b, y, s, r⟩ := x; dsimp only at h ⊢
    have : Has _ b w.fst := ⟨h.1⟩; have : Has _ y w.snd.fst := ⟨h.2.1⟩; have : Has _ s w.snd.snd.fst := ⟨h.2.2.1⟩
    have : Has _ r w.snd.snd.snd := ⟨h.2.2.2⟩
    apply Ev.le
    · apply evOpen 3; simp only [nest]
      refine' (lifeAt_builds k).call (b.life y r, b.n, b.plan y s) (ev_pair (use2 (ev b) ((ev y).two (ev r)) fun _ _ p ⟨_, _, e, q, q'⟩ =>
        e ▸ grow_made.spec G E β j b y r _ _ _ p q q') (ev_pair (r' := planner b.home) (ev b.n) ?a))
      case' a => skip
      apply Ev.keep (x := if s then { b.p with failed := false } else b.p) (r := planner b.home)
      · exact Safe.evIte Ev.wantCode (fun _ => Ev.comp (ev b.p) (signed_made.spec G E _ _)) fun _ => ev b.p
      intro u p
      have e : ∀ i ∈ b.i :: b.W, i ∉ (if s then { b.p with failed := false } else b.p).suspects := fun i g => by
        split_ifs <;> exact (h.1.2.2.2.2.2.2.2.1 i g).2
      unfold Turn.plan
      generalize (if s then { b.p with failed := false } else b.p) = q at p e ⊢
      have : Has _ q u := ⟨p⟩
      exact Ev.caseOption (·.elim q (q.note b.home (b.i :: b.W))) (ev y) (ev q) fun z =>
        ev_note (ev b.c.a.key.committee) (ev q) (ev (b.i :: b.W)) (by simp) (h.1.2.2.2.2.2.1.imp ne_of_lt) e (ev_snd z.ok)
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Coordinator
