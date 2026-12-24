import Ml87.Nilas.Proof.Steps.LateAnswer
-- A copy of `Nilas.Proof.Steps.LateCorrupt` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Corruption: all that the party's runs have not shown is shown -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {g : Table P I} {u ℓ : ℕ} {X X' : ℕ → ℕ → Prop}
  {s : Held P I} {c : VBox P U} {d : Desk P I} {st : ShortLived.State (signer P)} {r r' : Run I.PK P.b}

/-- Matching states in which the parties are those of `G`. -/
def Still (g : Table P I) (X : ℕ → ℕ → Prop) (u : ℕ) (a : Rho × Mat) (G : State P I) (y : Held P I × VBox P U)
    (y' : Desk P I × CoreState P) : Prop := y.1.1.1 = a ∧ y'.2.1 = a ∧ Match g X u y.1 y.2 y'.1 y'.2.2 ∧ Parties G y.1.2
theorem Match.widen (h : Match g X u s c d st) (k : ∀ m r r', m ≠ u → s.2.runs m = some r → d.g.runs m = some r' →
    Other (X m) s.1.1 m r r' c d → Other (X' m) s.1.1 m r r' c d) : Match g X' u s c d st :=
  ⟨h.keys, h.same, h.good, h.runs, h.below, h.cells, h.used, h.written, h.kept, h.known,
    fun m r r' ne e e' => k m r r' ne e e' (h.others m r r' ne e e'), h.fresh, h.live⟩
theorem Match.congr (h : Match g X u s c d st) (e : ∀ m k, X' m k ↔ X m k) : Match g X' u s c d st := by
  rw [show X' = X from funext fun m => funext fun k => propext (e m k)]; exact h
/-- One step of the loop over the nonces, on each side. -/
def boxNonce (U ℓ : ℕ) (s : Held P I) (k : ℕ) : Boxed P I U (Held P I) := match s.2.runs ℓ with
  | some r => match r.nonces k with
    | some e => if e.bound.isSome then pure s else (·.2) <$> showNonceBox P I U ℓ r k e s
    | none => pure s
  | none => pure s
def deskNonce (a : Rho × Mat) (ℓ : ℕ) (kid : Dig) (d : Desk P I) (k : ℕ) : Low P I (Desk P I) := match d.g.runs ℓ with
  | some r => match r.nonces k with
    | some e => if e.bound.isSome then pure d else (·.2) <$> showNonce P I ℓ r kid k e (enc P.b (image a.2 e.y)) d
    | none => pure d
  | none => pure d
theorem show_nonce (h : Match g X u s c d st) (ne : ℓ ≠ u) (hr : s.2.runs ℓ = some r) {o} (ho : r.opened = some o) {k}
    (hx : ¬ X ℓ (k + 1)) :
    Tracks (fun y y' => Still g (fun m j => X m j ∨ (m = ℓ ∧ j = k + 1)) u s.1.1 s.2 y y' ∧
        ∃ q, y.1.2.runs ℓ = some q ∧ q.opened = some o ∧ q.made = r.made) (fun y => y.2.lost)
      (left g u (boxNonce U ℓ s k) c) (right' g (deskNonce s.1.1 ℓ o.kid d k) (s.1.1, st)) := by
  obtain ⟨r', hr', w⟩ := h.pair hr
  have still (n : ∀ e, r'.nonces k = some e → e.bound ≠ none) : Match g (fun m j => X m j ∨ (m = ℓ ∧ j = k + 1)) u s c d st :=
    h.widen fun m q q' _ e e' ot => ⟨ot.spent, fun b => ot.shown (b.imp_right fun b => b.elim id fun b => by omega),
      fun a b => ot.held a fun x => b (.inl x), fun j x hj b => ot.shown' j x hj (b.elim .inl fun b => b.elim .inr fun b => by
        obtain ⟨rfl, b⟩ := b
        obtain rfl : j = k := by omega
        cases hr'.symm.trans e'; exact .inl (n x hj)),
      fun j x hj => let ⟨l, o, ho, f⟩ := ot.held' j x hj; ⟨l, o, ho, fun a b => f a fun x => b (.inl x)⟩⟩
  have same := congrFun (congrArg Run.nonces w) k
  simp only [boxNonce, deskNonce, hr, hr']
  cases hn' : r'.nonces k with
  | none =>
    have hn : r.nonces k = none := by simpa [wipe, hn'] using same.symm
    rw [hn]
    exact .pure ⟨⟨rfl, rfl, still fun _ e => (by rw [hn'] at e; cases e), .refl _⟩, r, hr, ho, rfl⟩
  | some e =>
    obtain ⟨y, op, hn⟩ := wipe_some (x := r.nonces k) (e := e) (by simpa only [wipe, hn'] using same.symm)
    rw [hn]
    dsimp only
    by_cases b : e.bound.isSome
    · rw [if_pos b, if_pos b]
      exact .pure ⟨⟨rfl, rfl, still fun _ k => (by cases hn'.symm.trans k; exact Option.isSome_iff_ne_none.1 b), .refl _⟩,
        r, hr, ho, rfl⟩
    have free : e.bound = none := by simpa using b
    have k' := other_showNonce (X' := fun m j => X m j ∨ (m = ℓ ∧ j = k + 1)) h ne hr hr'
      ((congrArg Run.opened w :).trans ho) hn' free hx y op e.op e.bound r.count s.2.log (fun _ => le_rfl)
      (fun m c => by simp [c]) (.inr (.inr ⟨rfl, rfl⟩)) fun j c => by simp [c]
    rw [if_neg b, if_neg b, left_map, Plan.right_map]
    have el : showNonceBox P I U ℓ r k ⟨y, op, e.cm, e.bound⟩ s = showNonceBox P I U ℓ
        { r with nonces := update r.nonces k (some ⟨y, op, e.cm, e.bound⟩), count := r.count } k ⟨y, op, e.cm, e.bound⟩
        (s.1, { s.2 with log := s.2.log }) := by simp only [showNonceBox, update_idem]
    have er : showNonce P I ℓ r' o.kid k e (enc P.b (image s.1.1.2 e.y)) d = showNonce P I ℓ
        { r' with nonces := update r'.nonces k (some ⟨e.y, e.op, e.cm, e.bound⟩), count := r.count } o.kid k
        ⟨e.y, e.op, e.cm, e.bound⟩ (enc P.b (image s.1.1.2 e.y)) { d with g := { d.g with log := s.2.log } } := by
      rw [show r.count = r'.count from (congrArg Run.count w :).symm, ← h.same.2.2.2]
      simp only [showNonce, update_idem]
    rw [el, er]
    refine k'.map _ _ (fun y y' m => .inr ⟨⟨m.1.2.1, m.1.2.2.1, m.1.2.2.2⟩, ?_⟩) fun _ b => b
    obtain ⟨q, a, b, c⟩ := m.2
    exact ⟨q, a, b.trans ho, c⟩
theorem show_nonces (ne : ℓ ≠ u) {o a G n} (js : List ℕ) (nd : js.Nodup) : ∀ {X s c d st r}, Match g X u s c d st →
    s.1.1 = a → Parties G s.2 → s.2.runs ℓ = some r → r.opened = some o → r.made = n → (∀ k ∈ js, ¬ X ℓ (k + 1)) →
    Tracks (fun y y' => Still g (fun m j => X m j ∨ (m = ℓ ∧ ∃ k ∈ js, j = k + 1)) u a G y y' ∧
        ∃ q, y.1.2.runs ℓ = some q ∧ q.opened = some o ∧ q.made = n) (fun y : _ × VBox P U => y.2.lost)
      (left g u (js.foldlM (boxNonce U ℓ) s) c) (right' g (js.foldlM (deskNonce a ℓ o.kid) d) (a, st)) := by
  induction js with
  | nil => exact fun h e p hr ho hm _ => .pure ⟨⟨e, rfl, h.congr fun _ _ => by simp, p⟩, _, hr, ho, hm⟩
  | cons k js ih =>
    intro X s c d st r h e p hr ho hm hx
    subst e
    rw [List.foldlM_cons, List.foldlM_cons, left_bind, Plan.right_bind]
    refine (show_nonce h ne hr ho (hx k (.head _))).seq (fun y y' ⟨⟨e, e', m, p'⟩, q, hq, hqo, hqm⟩ => ?_)
      fun y b => left_lost g u _ _ b
    obtain ⟨d', a', st'⟩ := y'
    cases e'
    intro F F' z H
    refine ih (List.nodup_cons.1 nd).2 m e (p.trans p') hq hqo (hqm.trans hm) (fun j hj b => b.elim (hx j (.tail _ hj))
      fun b => (List.nodup_cons.1 nd).1 (by obtain rfl : j = k := by omega
                                            exact hj)) F F' z fun y y' ⟨⟨e, e', m, p⟩, t⟩ =>
        H y y' ⟨⟨e, e', m.congr fun _ _ => ?_, p⟩, t⟩
    simp only [List.mem_cons, exists_eq_or_imp, and_or_left, or_assoc]
theorem show_run (h : Match g X u s c d st) (ne : ℓ ≠ u) (hx : ∀ k, ¬ X ℓ k) :
    Tracks (Still g (fun m j => X m j ∨ m = ℓ) u s.1.1 s.2) (fun y => y.2.lost)
      (left g u (showRunBox P I U s ℓ) c) (right' g (showRun P I s.1.1 d ℓ) (s.1.1, st)) := by
  have off {Y : ℕ → ℕ → Prop} (e : ∀ m, m ≠ ℓ → ∀ j, Y m j ↔ X m j) {m} (k : m ≠ ℓ) : Y m = fun j => X m j ∨ m = ℓ :=
    funext fun j => by simp [k, e m k]
  simp only [showRunBox, showRun]
  cases hr : s.2.runs ℓ with
  | none =>
    rw [h.none hr]
    exact .pure ⟨rfl, rfl, h.widen fun m _ _ _ e _ ot => off (Y := X) (fun _ _ _ => .rfl) (fun k : m = ℓ => by rw [k, hr] at e; cases e) ▸ ot, .refl _⟩
  | some r =>
  obtain ⟨r', hr', w⟩ := h.pair hr
  have wo : r'.opened = r.opened := (congrArg Run.opened w :)
  rw [hr']
  dsimp only
  rw [wo]
  cases ho : r.opened with
  | none =>
    have e (q : Run I.PK P.b) (k : q.opened = none) : { q with opened := none } = q := by rw [← k]
    have k := other_showShare (X' := fun m j => X m j ∨ m = ℓ) h ne hr hr' (wo.trans ho) (hx 0) none
      (by rw [e r ho]; exact (h.good ℓ r hr).2) (fun m c => by simp [c]) (.inr (.inr rfl))
    rw [e r ho, e r' (wo.trans ho)] at k
    dsimp only
    rw [left_map, Plan.right_map]
    exact k.map _ _ (fun y y' m => .inr m.2) fun _ b => b
  | some o =>
    dsimp only
    rw [show r'.made = r.made from (congrArg Run.made w :)]
    intro F F' z H
    refine show_nonces ne (List.range r.made) List.nodup_range h rfl (.refl _) hr ho rfl (fun k _ => hx _) F F' z
      fun y y' ⟨⟨e, e', m, p⟩, q, hq, hqo, hqm⟩ => H y y' ⟨e, e', m.widen fun n t t' _ ht ht' ot => ?_, p⟩
    by_cases k : n = ℓ
    swap
    · exact off (Y := fun m j => X m j ∨ (m = ℓ ∧ ∃ k ∈ List.range r.made, j = k + 1)) (fun m k j => by simp [k]) k ▸ ot
    subst k
    cases hq.symm.trans ht
    obtain ⟨_, e'', w'⟩ := m.pair hq
    cases ht'.symm.trans e''
    have wo' : t'.opened ≠ none := by rw [show t'.opened = q.opened from (congrArg Run.opened w' :), hqo]; exact Option.some_ne_none _
    refine ⟨ot.spent, fun _ => ot.shown (.inl wo'), fun a => absurd a wo', fun j x hj _ => ot.shown' j x hj
      (.inr (.inr ⟨rfl, j, List.mem_range.2 ?_, rfl⟩)), fun j x hj =>
        let ⟨l, o, ho, _⟩ := ot.held' j x hj; ⟨l, o, ho, fun _ b => (b (.inr rfl)).elim⟩⟩
    rw [← hqm, ← show t'.made = q.made from (congrArg Run.made w' :)]; exact (ot.held' j x hj).1
theorem show_runs {a G} (l : List ℕ) (nd : l.Nodup) : ∀ {X s c d st}, Match g X u s c d st → s.1.1 = a → Parties G s.2 →
    (∀ ℓ ∈ l, ℓ ≠ u ∧ ∀ k, ¬ X ℓ k) → Tracks (Still g (fun m j => X m j ∨ m ∈ l) u a G) (fun y : _ × VBox P U => y.2.lost)
      (left g u (l.foldlM (showRunBox P I U) s) c) (right' g (l.foldlM (showRun P I a) d) (a, st)) := by
  induction l with
  | nil => exact fun h e p _ => .pure ⟨e, rfl, h.congr fun _ _ => by simp, p⟩
  | cons k l ih =>
    intro X s c d st h e p hx
    subst e
    rw [List.foldlM_cons, List.foldlM_cons, left_bind, Plan.right_bind]
    refine (show_run h (hx k (.head _)).1 (hx k (.head _)).2).seq (fun y y' ⟨e, e', m, p'⟩ => ?_) fun y b => left_lost g u _ _ b
    obtain ⟨d', a', st'⟩ := y'
    cases e'
    intro F F' z H
    refine ih (List.nodup_cons.1 nd).2 m e (p.trans p') (fun j hj => ⟨(hx j (.tail _ hj)).1, fun i b => b.elim
      ((hx j (.tail _ hj)).2 i) fun b => (List.nodup_cons.1 nd).1 (b ▸ hj)⟩) F F' z fun y y' ⟨e, e', m, p⟩ =>
        H y y' ⟨e, e', m.congr fun _ _ => ?_, p⟩
    simp only [List.mem_cons, or_assoc]
/-- A run that has shown all is the same on both sides. -/
theorem Other.eq {Y a} (h : Other Y a ℓ r r' c d) (w : wipe r' = wipe r) (y : ∀ k, Y k) : r' = r := by
  obtain ⟨s', op', ns, sp, rfl, hns⟩ := wipe_cases w
  obtain ⟨rfl, rfl⟩ : r.s = s' ∧ r.op = op' := h.shown (.inr (y 0))
  obtain rfl : r.spent = sp := h.spent
  obtain rfl : r.nonces = ns := funext fun k => by
    cases e : ns k with
    | none => simpa [e] using (hns k).symm
    | some x => exact h.shown' k x e (.inr (y _))
  rfl

/-! ## Steps keep the parties -/
theorem parties_fold {α : Type} {f : Held P I → α → Boxed P I U (Held P I)} (hf : ∀ s x, Leaves (fun y => Parties s.2 y.2) (f s x))
    (l : List α) : ∀ s, Leaves (fun y => Parties s.2 y.2) (l.foldlM f s) := by
  induction l with
  | nil => exact fun s => .refl _
  | cons x l ih => exact fun s => leaves_bind (hf s x) fun y p => (ih y).mono fun _ p' => p.trans p'
theorem parties_share (hr : s.2.runs ℓ = some r) {q : Run I.PK P.b} (e : q.p = r.p) :
    Leaves (fun y => Parties s.2 y.2.2) (showShareBox P I U ℓ q s) := leaves_seq _ fun _ => show Parties _ _ from .put hr (by exact e) _
theorem parties_nonce (hr : s.2.runs ℓ = some r) {q : Run I.PK P.b} (e : q.p = r.p) (k x log) :
    Leaves (fun y => Parties s.2 y.2.2) (showNonceBox P I U ℓ q k x (s.1, { s.2 with log := log })) :=
  leaves_seq _ fun _ => show Parties _ _ from .put hr (by exact e) _
theorem parties_run (s : Held P I) (ℓ) : Leaves (fun y => Parties s.2 y.2) (showRunBox P I U s ℓ) := by
  unfold showRunBox; split
  · exact .refl _
  next r hr =>
    split
    · exact leaves_bind (parties_share hr rfl) fun _ p => p
    · refine parties_fold (f := boxNonce U ℓ) (fun s k => ?_) _ s
      unfold boxNonce; split
      next q hq =>
        split
        · exact leaves_ite (fun _ => .refl _) fun _ => leaves_bind (parties_nonce hq rfl _ _ s.2.log) fun _ p => p
        · exact .refl _
      · exact .refl _
theorem corrupt_code {G : State P I} {p k} (e : G.keys[p]? = some k) (a keys) :
    (host P I a (.corrupt p) G).via (signing P I keys) = (fun _ => (some (k.2, (List.range G.next).filterMap fun ℓ =>
      (G.runs ℓ).filter (·.p = p)), { G with corrupt := p :: G.corrupt })) <$> (pure () : Code I.PK P.b Unit) := by
  rw [host, e]; rfl

theorem follows_corrupt (h : Match g (Exposed s.2) u s c d st) (nd : ¬ Dead u s.2) (p : ℕ) :
    Follows g u s.1.1 (left g u (boxHost P I U (.corrupt p) s) c)
      (right' g (coreHost P I U u s.1.1 (.corrupt p) d) (s.1.1, st)) := by
  have party (m) : (∃ r, d.g.runs m = some r ∧ r.p = p) ↔ ∃ r, s.2.runs m = some r ∧ r.p = p := by
    cases hr : s.2.runs m with
    | none => rw [h.none hr]
    | some r => obtain ⟨r', e, w⟩ := h.pair hr; simp [e, show r'.p = r.p from (congrArg Run.p w :)]
  simp only [boxHost, coreHost, h.same.2.1, h.same.2.2.1, party]
  generalize hl : ((List.range s.2.next).filter fun ℓ => p ∉ s.2.corrupt ∧ ∃ r, s.2.runs ℓ = some r ∧ r.p = p) = l
  have mem (m) : m ∈ l ↔ p ∉ s.2.corrupt ∧ ∃ r, s.2.runs m = some r ∧ r.p = p := by
    rw [← hl, List.mem_filter, decide_eq_true_iff, List.mem_range]
    exact ⟨And.right, fun k => ⟨let ⟨r, e, _⟩ := k.2; (h.good m r e).1, k⟩⟩
  rw [left_bind, Plan.right_bind]
  by_cases mine : u ∈ l
  · obtain ⟨-, r, hr, rfl⟩ := (mem u).1 mine
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h.below u r hr).2
    refine .lost fun y hy => ?_
    obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    have pa := left_leaves g u (parties_fold parties_run l s) c z hz
    obtain ⟨q, hq, e⟩ := pa.symm.run hr
    refine .inr (left_leaves g u (X := fun y => Dead u y.2.2) ?_ _ y hy)
    rw [plain, Plan.step, corrupt_code (pa.1 ▸ hk)]
    exact ⟨pa.2.2.1 ▸ (h.good u r hr).1, q, hq, e ▸ List.mem_cons_self⟩
  refine (show_runs l (hl ▸ List.nodup_range.filter _) h rfl (.refl _) fun m hm => ⟨fun e => mine (e ▸ hm), ?_⟩).seq
    (fun y y' ⟨e, e', m, pa⟩ => ?_) fun y b z hz => .inl (left_lost g u _ _ b z hz)
  · obtain ⟨np, r, hr, rfl⟩ := (mem m).1 hm
    exact not_exposed hr np
  obtain ⟨s', c'⟩ := y
  obtain ⟨d', a', st'⟩ := y'
  cases e'
  dsimp only at e m pa
  suffices k : Follows g u s'.1.1 (left g u (plain P I U (.corrupt p) s') c')
      (right' g (generic P I s'.1.1 (.corrupt p) d') (s'.1.1, st')) by rw [e] at k; exact k
  cases hk : s'.2.keys[p]? with
  | none =>
    refine follows_plain (x := .corrupt p) m (K := pure ()) (fun _ => (none, s'.2)) (fun _ => (none, d'.g)) (by rw [host, hk]; rfl)
      (by rw [host, m.same.1, hk]; rfl) fun _ _ L => ⟨rfl, (m.flag L).congr fun n j => ?_⟩
    rw [pa.exposed]
    refine ⟨.inl, fun b => b.elim id fun b => ?_⟩
    obtain ⟨-, r, hr, rfl⟩ := (mem n).1 b
    have := (h.below n r hr).2
    rw [← pa.1, hk] at this; cases this
  | some k =>
    have ex (n j) : Exposed { s'.2 with corrupt := p :: s'.2.corrupt } n j ↔ Exposed s.2 n j ∨ n ∈ l := by
      rw [mem]
      refine ⟨fun ⟨q, hq, b⟩ => ?_, fun b => ?_⟩
      · obtain ⟨r, hr, e⟩ := pa.run hq
        rw [← e, pa.2.1] at b
        by_cases c : r.p ∈ s.2.corrupt
        · exact .inl ⟨r, hr, c⟩
        · obtain rfl := (List.mem_cons.1 b).resolve_right c
          exact .inr ⟨c, r, hr, rfl⟩
      · rcases b with ⟨r, hr, c⟩ | ⟨-, r, hr, rfl⟩ <;> obtain ⟨q, hq, e⟩ := pa.symm.run hr
        · exact ⟨q, hq, .tail _ (by rw [e, pa.2.1]; exact c)⟩
        · exact ⟨q, hq, e ▸ .head _⟩
    refine follows_plain m _ _ (corrupt_code hk ..) (corrupt_code (m.same.1 ▸ hk) ..) fun _ _ L => ⟨?_, ?_⟩
    · refine congrArg (fun z => some (k.2, z)) ?_
      rw [m.same.2.2.1]
      refine List.filterMap_congr fun n _ => ?_
      cases hq : s'.2.runs n with
      | none => rw [m.none hq]
      | some q =>
        obtain ⟨q', hq', w⟩ := m.pair hq
        rw [hq']
        by_cases c : q.p = p
        · have x (j) : Exposed s.2 n j ∨ n ∈ l := (ex n j).1 ⟨q, hq, c ▸ .head _⟩
          have ne : n ≠ u := fun e => (x 0).elim (fun ⟨r, hr, b⟩ => nd ⟨e ▸ (h.good n r hr).1, r, e ▸ hr, b⟩) fun b => mine (e ▸ b)
          rw [(m.others n q q' ne hq hq').eq w x]
        · simp [Option.filter, c, show q'.p = q.p from (congrArg Run.p w :)]
    · have M := (m.flag L).congr ex
      refine ⟨M.keys, ⟨M.same.1, congrArg (p :: ·) M.same.2.1, M.same.2.2⟩, M.good, M.runs, M.below, M.cells, M.used, M.written, M.kept,
        M.known, fun n r r' ne e e' => ?_, M.fresh, fun r e => ?_⟩
      · obtain ⟨a1, a2, a3, a4, a5⟩ := M.others n r r' ne e e'
        exact ⟨a1, a2, a3, a4, a5⟩
      · obtain ⟨D, msgs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := M.live r e
        exact ⟨D, msgs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
end Nilas.Steps
