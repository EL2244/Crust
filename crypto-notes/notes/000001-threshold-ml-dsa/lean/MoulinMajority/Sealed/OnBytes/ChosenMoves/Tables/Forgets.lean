import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Noting
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Unique
import MoulinMajority.Sealed.OnBytes.Tables.Swaps
/-! # A machine keeps the bytes of the masks for each name that it uses -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {T : Site} {K : MoulinMajority.Kem} {w : Pinned G} {N N' : List Made} {W : Wire G} {i : Party G} {a : Seat G}
/-! ## One call at fixed tables -/
variable {g : (z : Veiled G) → Veiled.Ans G z} {l : Tops}
def Kept' (T : Site) (w : Pinned G) (g : (z : Veiled G) → Veiled.Ans G z) (l : Tops) (N : List Made) : Prop :=
  (∀ x ∈ l, x.2 = w.topAt T (g (.inr (block 62 x.1.cx 0))) x.1) ∧ ∀ m ∈ N, ∃ y, (m, y) ∈ l
abbrev keepsOn (T : Site) (w : Pinned G) (z : Oracle G) (l : Tops) := (keeping w.1 z l).via (asVeiled T w)
abbrev dropsOn (T : Site) (w : Pinned G) (z : Oracle G) (l : Tops) : Veileds G (Oracle.Ans G z × Tops) := (·, l) <$> fromMask T w z
theorem Kept'.read (k : Kept' T w g l N) {m} (h : m ∈ N) : l.read m = w.topAt T (g (.inr (block 62 m.cx 0))) m := by
  obtain ⟨v, u⟩ := k.2 m h
  unfold Tops.read
  cases q : l.lookup m with
  | none => exact absurd (beq_self_eq_true m) (by simpa using List.lookup_eq_none_iff.1 q _ u)
  | some v => obtain ⟨p, p', rfl, -⟩ := List.lookup_eq_some_iff.1 q; exact k.1 (m, v) (by simp)
theorem Kept'.tells (k : Kept' T w g l N) {parts : List Bytes} {n ρ} (h : nameAt parts n ρ ∈ N) : Tells (G := G) l.read (parts.getD n []) ρ ↔ Tells (G := G) (w.top T) (parts.getD n []) ρ := by
  have : l.read ⟨(parts.getD n []).drop 2, 0, ρ, ρ⟩ = w.top T ⟨(parts.getD n []).drop 2, 0, ρ, ρ⟩ := (k.read h).trans (if_pos rfl)
  simp only [Tells, this]
theorem Kept'.names (k : Kept' T w g l N) {t : Task G} {parts} (h : Spans N t parts) : Names l.read t parts ↔ Names (w.top T) t parts :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr (k.tells h.1) (imp_congr_right fun r => and_congr_left fun _ => k.tells (h.2 r))
theorem plain_same (k : Kept' T w g l N) {z} (h : Plainly (Noted N) (fun d => Spans N d.t d.parts) z) : fixed g (keepsOn T w z l) = fixed g (dropsOn T w z l) := by
  rcases z with (z | z) | ⟨s, x, y, m, c, c'⟩ | ⟨s, d, x, y⟩ | _ | _ | _ | _ | _
  case inr.context => exact h.elim
  case inr.cohort => exact h.elim
  case inr.half =>
    have e : further (G := G) w.1 l.read (.half s x y (m, c, c')) = further (G := G) w.1 (w.topAt T (g (.inr (block 62 m.cx 0)))) (.half s x y (m, c, c')) := by
      by_cases n : m.own = 0
      · have : m ∈ N := by obtain ⟨cx, own, ρ, ρ'⟩ := m; cases n; exact h
        simp only [further, k.read this]
      · simp only [further, n, false_and, if_false]
    exact congrArg (fun o : Option Fun => fixed g ((·, l) <$> open' (o.elim (.ask (.inr (.inr (.inr (.half s x y (m, c, c'))))) .ret)
      fun f => (fun v => cutMore (G := G) (.half s x y (m, c, c')) (bytesOf f v)) <$> fn f))) e
  case inr.coins =>
    have e : further (G := G) w.1 l.read (.coins s d x y) = further (G := G) w.1 (w.top T) (.coins s d x y) := by simp only [further, k.names h]
    exact congrArg (fun o : Option Fun => fixed g ((·, l) <$> open' (o.elim (.ask (.inr (.inr (.inr (.coins s d x y)))) .ret)
      fun f => (fun v => cutMore (G := G) (.coins s d x y) (bytesOf f v)) <$> fn f))) e
  all_goals rfl
theorem serve_plain (k : Kept' T w g l N) {q : Prog (Oracle G) (Oracle.Ans G) β} (h : Runs (Plainly (Noted N) fun d => Spans N d.t d.parts) Any q) :
    fixed g (q.serve (keepsOn T w) l) = (fixed g (q.via (fromMask T w))).map (·, l) := by
  induction q with
  | ret a => exact (PMF.pure_map (·, l) a).symm
  | draw p f ih => exact (congrArg p.bind (funext fun b => ih b (h b))).trans (PMF.map_bind ..).symm
  | ask z f ih =>
    show fixed g (keepsOn T w z l >>= _) = (fixed g (fromMask T w z >>= _)).map _
    rw [fixed_bind, fixed_bind, plain_same k h.1, fixed_map, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => ih y (h.2 y))
theorem serve_drops (q : Prog (Oracle G) (Oracle.Ans G) β) (l) : q.serve (dropsOn T w) l = (·, l) <$> q.via (fromMask T w) := by
  induction q with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask z f ih =>
    show (_ <$> fromMask T w z) >>= _ = _ <$> (fromMask T w z >>= _)
    rw [bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
theorem block_ofFn (y : Low) : block 62 (List.ofFn y) 0 = y := funext fun k =>
  (List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega)).trans ((List.getElem_ofFn ..).trans (congrArg y (Fin.ext (by simp))))
theorem ofFn_getD {n : ℕ} (y : Bytes) (h : y.length = n) : List.ofFn (fun k : Fin n => y.getD k 0) = y :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun k a b => (List.getElem_ofFn ..).trans (List.getD_eq_getElem _ _ b)
theorem masked_bytes (y : Bytes) (ρ : ℕ × ℕ) (u : Low) (m : Mask) :
    List.ofFn (show Dig from masked T (.hash y) ρ u m) = T.top m ⟨List.ofFn u, 0, ρ.1, ρ.2⟩ ++ List.ofFn u :=
  ofFn_getD (n := 64) _ (by rw [List.length_append, List.length_ofFn]; rfl)
theorem notes_at {y : Bytes} {ρ : ℕ × ℕ} {u : Low} {m : Mask} (e : fixed g (veiledFn T w (.hash y)) = .pure (masked T (.hash y) ρ u m)) :
    fixed g ((notes y ρ.1 ρ.2 l).via (asVeiled T w)) = .pure (u, l ++ [(⟨List.ofFn u, 0, ρ.1, ρ.2⟩, T.top m ⟨List.ofFn u, 0, ρ.1, ρ.2⟩)]) := by
  show fixed g (veiledFn T w (.hash y) >>= _) = _
  rw [fixed_bind, e, PMF.pure_bind]
  refine congrArg PMF.pure (Prod.ext (funext fun k => (dif_pos (show k.val + 2 < 64 by omega)).trans ?_) ?_)
  · exact (List.getD_eq_getElem (List.ofFn u) 0 (by rw [List.length_ofFn]; exact k.2)).trans (List.getElem_ofFn ..)
  · exact congrArg (fun v : Bytes => l ++ [((⟨v.drop 2, 0, ρ.1, ρ.2⟩ : Made), v.take 2)]) (masked_bytes y ρ u m)
variable (one : (∀ y ρ, Lists w.1 y ρ → cohortAt w.1 (hashIn "cohort" [y]) = some (ρ, ρ)) ∧
  ∀ parts ρ ρ', (further (G := G) w.1 (w.top T) (.context parts ρ ρ')).isSome → taskAt T w (hashIn "task" parts) = some (ρ, ρ'))
include one
theorem cohort_read {y ρ} (h : Lists w.1 y ρ) : let f := hashIn "cohort" [y]; let u := lowOf f (g (.inl (.inr (.inl f))))
    fixed g (veiledFn T w f) = .pure (masked T f (ρ, ρ) u (w.2 u)) := by
  intro f u
  rw [veiledFn, not_task (by decide +kernel), pinLeft, one.1 y ρ h]; rfl
omit one in
theorem Kept'.grow (k : Kept' T w g l N) {m : Made} {v} (e : v = w.topAt T (g (.inr (block 62 m.cx 0))) m) : Kept' T w g (l ++ [(m, v)]) (m :: N) :=
  ⟨fun z u => (List.mem_append.1 u).elim (k.1 z) fun u => by cases List.mem_singleton.1 u; exact e, fun z u => by
    rcases List.mem_cons.1 u with rfl | u
    exacts [⟨_, List.mem_append_right _ List.mem_cons_self⟩, (k.2 z u).imp fun _ => List.mem_append_left _]⟩
theorem context_both (k : Kept' T w g l N) {parts ρ ρ'} (h : Hashing T w N (.context parts ρ ρ')) : ∃ (y : Low) (l' : Tops), fixed g (keepsOn T w (.inr (.context parts ρ ρ')) l) = .pure (y, l') ∧
    fixed g (fromMask T w (.inr (.context parts ρ ρ'))) = .pure y ∧ Kept' T w g l' (⟨List.ofFn y, 0, ρ, ρ'⟩ :: N) := by
  obtain ⟨f, q⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨rfl, S, key, rfl, n⟩ := context_form q
  let u := lowOf (hashIn "task" parts) (g (.inl (.inr (.inl (hashIn "task" parts)))))
  have c : further (G := G) w.1 l.read (.context parts key.committee ρ') = some (hashIn "task" parts) :=
    if_pos ⟨S, key, rfl, (k.names (t := .reshare S key ρ') ⟨h.2.1, fun _ => h.2.2⟩).2 n⟩
  refine ⟨u, _, ?_, ?_, k.grow (v := T.top (g (.inr u)) ⟨List.ofFn u, 0, key.committee, ρ'⟩) ?_⟩
  · rw [keepsOn, keeping, if_pos (by rw [c]; rfl)]
    refine notes_at (ρ := (key.committee, ρ')) ?_
    show fixed g (veiledFn T w (hashIn "task" parts)) = _
    simp only [veiledFn, one.2 _ _ _ h.1]; rfl
  · exact congrArg (fun o : Option Fun => fixed g (open' (o.elim (.ask (.inr (.inr (.inr (.context parts key.committee ρ')))) .ret)
      fun f => (fun v => cutMore (G := G) (.context parts key.committee ρ') (bytesOf f v)) <$> fn f))) q
  · dsimp only; rw [block_ofFn]; exact (if_neg (n.2.2.2.2 rfl).2).symm
theorem cohort_both (k : Kept' T w g l N) {y ρ} (h : Lists w.1 y ρ) : ∃ (u : Low) (l' : Tops), fixed g (keepsOn T w (.inr (.cohort y ρ)) l) = .pure (u, l') ∧
    fixed g (fromMask T w (.inr (.cohort y ρ))) = .pure u ∧ Kept' T w g l' (⟨List.ofFn u, 0, ρ, ρ⟩ :: N) := by
  let u := lowOf (hashIn "cohort" [y]) (g (.inl (.inr (.inl (hashIn "cohort" [y])))))
  refine ⟨u, _, ?_, ?_, k.grow (v := T.top (w.2 u) ⟨List.ofFn u, 0, ρ, ρ⟩) ?_⟩
  · rw [keepsOn, keeping, if_pos h]; exact notes_at (ρ := (ρ, ρ)) (cohort_read one h)
  · exact congrArg (fun o : Option Fun => fixed g (open' (o.elim (.ask (.inr (.inr (.inr (.cohort y ρ)))) .ret)
      fun f => (fun v => cutMore (G := G) (.cohort y ρ) (bytesOf f v)) <$> fn f))) (show further w.1 (w.top T) (.cohort y ρ) = some _ from if_pos h)
  · rw [Pinned.topAt, if_pos rfl, Pinned.top]; dsimp only; rw [block_ofFn]
variable {spare : Party G → Dig} {hedge : Dig}
theorem one_wish (k : Kept' T w g l N) {x : Wish G} (h : Hashing T w N x ∨ Plain N x) (b) {F F' : (x.Ans × RealKem.Purse G) × Tops → ℝ≥0∞}
    (next : ∀ y l', Kept' T w g l' (noteW x y.1 N) → F (y, l') ≤ F' (y, [])) :
    avg (fixed g (((Wish.real i spare hedge x).serve (RealKem.Purse.use K i) b).serve (keepsOn T w) l)) F ≤
      avg (fixed g (((Wish.real i spare hedge x).serve (RealKem.Purse.use K i) b).serve (dropsOn T w) [])) F' := by
  rw [serve_drops, fixed_map, avg_map]
  rcases h with h | h
  · cases x <;> try exact h.elim
    · obtain ⟨y, l', u, u', k'⟩ := context_both one k h
      show avg (fixed g (keepsOn T w (.inr (.context ..)) l >>= _)) _ ≤ avg (fixed g (fromMask T w (.inr (.context ..)) >>= _)) _
      rw [fixed_bind, fixed_bind, u, u', PMF.pure_bind, PMF.pure_bind]
      exact (avg_pure ..).trans_le ((next (y, b) _ k').trans_eq (avg_pure (y, b) (F' ∘ (·, []))).symm)
    · obtain ⟨y, l', u, u', k'⟩ := cohort_both one k h
      show avg (fixed g (keepsOn T w (.inr (.cohort ..)) l >>= _)) _ ≤ avg (fixed g (fromMask T w (.inr (.cohort ..)) >>= _)) _
      rw [fixed_bind, fixed_bind, u, u', PMF.pure_bind, PMF.pure_bind]
      exact (avg_pure ..).trans_le ((next (y, b) _ k').trans_eq (avg_pure (y, b) (F' ∘ (·, []))).symm)
  rw [serve_plain k (runs_real (fun _ u => u) spare hedge h b), avg_map]
  exact avg_le_avg fun y _ => next y l ((note_same h _).symm ▸ k)
theorem walk_served (p : Acts G β) : ∀ {b l N} {U : β → List Made → Prop} {F F' : (β × RealKem.Purse G) × Tops → ℝ≥0∞}, Walk T w p N U → Kept' T w g l N →
    (∀ y l' N', U y.1 N' → Kept' T w g l' N' → F (y, l') ≤ F' (y, [])) →
    avg (fixed g (((p.via (Wish.real i spare hedge)).serve (RealKem.Purse.use K i) b).serve (keepsOn T w) l)) F ≤
      avg (fixed g (((p.via (Wish.real i spare hedge)).serve (RealKem.Purse.use K i) b).serve (dropsOn T w) [])) F' := by
  induction p with
  | ret a => exact fun h k next => (avg_pure ..).trans_le ((next (a, _) _ _ h k).trans_eq (avg_pure ..).symm)
  | draw q f ih => exact fun h k next => (avg_bind ..).trans_le ((avg_le_avg fun y _ => ih y (h y) k next).trans_eq (avg_bind ..).symm)
  | ask x f ih =>
    intro b l N U F F' h k next
    show avg (fixed g (Prog.serve _ (Prog.serve _ (Wish.real i spare hedge x >>= _) b) l)) F ≤ avg (fixed g (Prog.serve _ (Prog.serve _ (Wish.real i spare hedge x >>= _) b) [])) F'
    rw [Common.serve_seq, Common.serve_seq, Common.serve_seq, fixed_bind, fixed_bind, avg_bind, avg_bind]
    exact one_wish one k h.1 b fun y l' k' => ih y.1 (h.2 y.1) k' next

/-! ## The order -/
theorem tells_at {y ρ u} (h : Lists w.1 y ρ) (m : u ∈ (fixed g (veiledFn T w (hashIn "cohort" [y]))).support) : Tells (G := G) (w.top T) (List.ofFn (show Dig from u)) ρ := by
  rw [cohort_read one h] at m
  cases (PMF.mem_support_pure_iff ..).1 m
  have e := masked_bytes (T := T) (encode [label "cohort", y]) (ρ, ρ) (lowOf (hashIn "cohort" [y]) (g (.inl (.inr (.inl (hashIn "cohort" [y])))))) (w.2 (lowOf (hashIn "cohort" [y]) (g (.inl (.inr (.inl (hashIn "cohort" [y])))))))
  refine ⟨List.length_ofFn, h.1, ?_⟩
  erw [e]
  exact congrArg (fun v => T.top (w.2 v) ⟨[], 0, ρ, ρ⟩) (block_ofFn _)
omit one in
theorem ask_support {z : Octet G} {k : Octet.Ans G z → Octets G β} {o} (m : o ∈ (fixed g ((Prog.ask z k).via (veiled T w))).support) :
    ∃ y ∈ (fixed g (veiled T w z)).support, o ∈ (fixed g ((k y).via (veiled T w))).support :=
  (PMF.mem_support_bind_iff ..).1 ((fixed_bind g (veiled T w z) fun y => (k y).via (veiled T w)).subst (motive := fun p : PMF β => o ∈ p.support) m)
omit one in
theorem shape_three {parts : List Bytes} {ρ ρ' S key σ name} (h : shape (G := G) parts ρ ρ' = some (.reshare S key σ, name)) : parts.getD 1 [] = [3] := by
  match parts, h with
  | version :: [kind] :: [K] :: _ :: listed :: name' :: more, h =>
    replace h := (Option.ite_none_right_eq_some.1 h).2
    split at h
    · split at h <;> cases h
    · split at h <;> cases h
    · exact congrArg (fun k : Fin 256 => [k]) (Fin.ext ‹kind.val = 3›)
    · split at h <;> cases h
    · cases h
theorem start_tested {p parts s key joins ρ ρ' about o} (home : parts.getD 1 [] = [3] → ∀ k ∈ key, k.committee = ρ) (m : o ∈ (fixed g ((startOn w.1 K i p parts s key joins ρ ρ' about).via (veiled T w))).support) :
    ∀ p t s parts about, o = .start p t s parts about → Tested T w t parts about := by
  obtain ⟨u, mu, m₁⟩ := ask_support m
  obtain ⟨v, mv, m₂⟩ := ask_support m₁
  refine leaves_at (P := fun o : Order G => ∀ p t s parts about, o = .start p t s parts about → Tested T w t parts about) (leaves_via ?_ _) o m₂
  show Leaves _ (if _ then _ else _)
  split
  swap; · exact nofun
  rename_i c
  have go (t : Task G) (b : Prop) (r : b → t matches .reshare .. → parts.getD 6 [] = List.ofFn (show Dig from v) ∧ t.committee ≠ target t) :
      ∀ p' t' s' parts' about', (if b ∧ Takes w.1 K i t about then .start p t s parts about else .copy p p : Order G) = .start p' t' s' parts' about' → Tested T w t' parts' about' := by
    intro _ _ _ _ _ e
    split at e <;> cases e
    rename_i q
    exact ⟨c.2.2.1, c.2.2.2, q.2.1, q.2.2.1, c.1 ▸ tells_at one q.2.1 mu, fun z => ⟨(r q.1 z).1 ▸ tells_at one q.2.2.1 mv, (r q.1 z).2⟩⟩
  split
  · exact go _ _ fun _ => nofun
  · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => go _ _ fun _ => nofun
  · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => go _ _ fun q _ => ⟨q.2.2.1, fun z => q.2.2.2.1 ((home (shape_three ‹_›) _ rfl).symm.trans z)⟩
  · exact nofun
theorem ordered_tested {l x o} (m : o ∈ (fixed g ((ordered K w i l x).via (veiled T w))).support) :
    ∀ p t s parts about, o = .inr (.start p t s parts about) → Tested T w t parts about := by
  rcases x with c | b
  · cases (PMF.mem_support_pure_iff ..).1 m; exact nofun
  rw [ordered, Sum.elim_inr, Hop.via_map, fixed_map] at m
  obtain ⟨o, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  intro p t s parts about e
  cases e
  obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := leaves_at (leaves_via (order_leaves i l b) _) _ m'
  · cases h
  · cases h
  refine start_tested one (fun e k u => ?_) m' _ _ _ _ _ rfl
  rw [e, if_neg (by decide), Option.mem_def.1 u]; rfl

/-! ## The run -/
omit one in
def Alike (T : Site) (K : MoulinMajority.Kem) (w : Pinned G) (g : (z : Veiled G) → Veiled.Ans G z) (c c' : Config (onBytes K G)) : Prop :=
  c.log = c'.log ∧ c.shared = c'.shared ∧ ∀ i, c'.state i = ((c.state i).1, [], (c.state i).2.2) ∧ ∃ N, Kept' T w g (c.state i).2.1 N ∧ DeskOk T w N (c.state i).1.1.2
theorem answer_le (x) {c c' : Config (onBytes K G)} (h : Alike T K w g c c') {F F' : _ → ℝ≥0∞} (next : ∀ r d d', Alike T K w g d d' → F (r, d) ≤ F' (r, d')) :
    avg (fixed g (answering K w (veiled T w) (keepsOn T w) x c)) F ≤ avg (fixed g (answering K w (veiled T w) (dropsOn T w) x c')) F' := by
  obtain ⟨lg, st, sh⟩ := c; obtain ⟨lg', st', sh'⟩ := c'
  obtain ⟨rfl, rfl, e⟩ := h
  dsimp only at e
  have h : Alike T K w g ⟨lg, st, sh⟩ ⟨lg, st', sh⟩ := ⟨rfl, rfl, e⟩
  cases x with
  | oracle z => simp only [answering, fixed_map, avg_map]; exact avg_le_avg fun y _ => next _ _ _ h
  | corrupt => exact (avg_pure ..).trans_le ((next _ _ _ h).trans_eq (avg_pure ..).symm)
  | ideal => exact (avg_pure ..).trans_le ((next _ _ _ h).trans_eq (avg_pure ..).symm)
  | step i run x =>
    simp only [answering, (e i).1]
    split_ifs
    swap; · exact (avg_pure ..).trans_le ((next _ _ _ h).trans_eq (avg_pure ..).symm)
    rw [fixed_bind, fixed_bind, avg_bind, avg_bind]
    refine avg_le_avg fun o m => ?_
    rw [fixed_map, fixed_map, avg_map, avg_map]
    obtain ⟨N, k, d⟩ := (e i).2
    refine walk_served one _ (walk_step d (ordered_tested one m)) k fun y l' N' u k' => next _ _ _ ⟨rfl, rfl, fun j => ?_⟩
    by_cases q : j = i
    · subst q; simp only [stepped, update_self]; exact ⟨trivial, N', k', u⟩
    · simp only [stepped]
      rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact e j
omit one
theorem ending_le (win : Goal (layered (wire K G)) α) (a) {c c' : Config (onBytes K G)} (h : Alike T K w g c c') :
    fixed g (ending K w (veiled T w) win a c) True ≤ fixed g (ending K w (veiled T w) win a c') True := by
  have r : asRead c = asRead c' := by
    simp only [asRead, h.1, h.2.1, fun i => (h.2.2 i).1]
  have s : ¬ Split c := fun ⟨i, _, x, m, y, m', e, n⟩ => let ⟨_, k, _⟩ := (h.2.2 i).2; n (by rw [k.1 x m, k.1 y m', e])
  have s' : ¬ Split c' := fun ⟨i, _, x, m, _⟩ => by rw [(h.2.2 i).1] at m; cases m
  simp only [ending, r, s, s']
  exact le_rfl
theorem lazy_none' {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : Leaves (¬ ·) p) (t) : lazy ν p t True = 0 := by
  induction p generalizing t with
  | ret a => exact PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
  | draw q k ih => simp only [lazy, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
  | ask z k ih =>
    unfold lazy
    cases t z with
    | some v => exact ih v (h v) t
    | none => simp only [PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
theorem forgets_of (one : Unique) : Forgets := fun G T K α win A hG hT => by
  have : ∀ z, Countable (Veiled.Ans G z) := fun z => by
    rcases z with (z | f | x | x) | _
    exacts [by cases z <;> infer_instance, by cases f <;> infer_instance, by rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> infer_instance,
      by cases x <;> infer_instance, inferInstance]
  rw [keptGame, chance_par, chance_par]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have mono {γ} (p : PMF γ) {f f' : γ → PMF Prop} (h : ∀ b, f b True ≤ f' b True) : p.bind f True ≤ p.bind f' True := by
    rw [PMF.bind_apply, PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h b) _
  refine mono _ fun u => mono _ fun hedge => mono _ fun x => mono _ fun c => ?_
  by_cases hw : Pinned.Good (RealKem.publicKeys K x, c)
  swap
  · refine (lazy_none' _ ?_ _).trans_le zero_le
    refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun b _ => ?_
    exact fun v : _ ∧ _ => hw v.1
  refine Common.Threshold.Witness.lazy_le_lazy _ _ _ _ fun g => ?_
  let w : Pinned G := (RealKem.publicKeys K x, c)
  have run (p : Prog (Threshold.Move (onBytes K G)) Threshold.Move.Reply α) : ∀ d d', Alike T K w g d d' →
      avg (fixed g (p.serve (answering K w (veiled T w) (keepsOn T w)) d)) (fun r => fixed g (ending K w (veiled T w) win r.1 r.2) True) ≤
      avg (fixed g (p.serve (answering K w (veiled T w) (dropsOn T w)) d')) fun r => fixed g (ending K w (veiled T w) win r.1 r.2) True := by
    induction p with
    | ret a => exact fun d d' h => (avg_pure ..).trans_le ((ending_le win a h).trans_eq
        (avg_pure (a, d') fun r => fixed g (ending K w (veiled T w) win r.1 r.2) True).symm)
    | draw q k ih => exact fun d d' h => (avg_bind ..).trans_le ((avg_le_avg fun b _ => ih b d d' h).trans_eq (avg_bind ..).symm)
    | ask y k ih =>
      intro d d' h
      show avg (fixed g (answering K _ _ _ y d >>= _)) _ ≤ avg (fixed g (answering K _ _ _ y d' >>= _)) _
      rw [fixed_bind, fixed_bind, avg_bind, avg_bind]
      exact answer_le (one G T w hG hT hw) y h fun r e e' h => ih r e e' h
  show fixed g (_ >>= _) True ≤ fixed g (_ >>= _) True
  rw [fixed_bind, fixed_bind, PMF.bind_apply, PMF.bind_apply]
  exact run _ _ _ ⟨rfl, rfl, fun i => ⟨rfl, [], ⟨nofun, nofun⟩, nofun, nofun⟩⟩
theorem forgets : Forgets := forgets_of unique
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
