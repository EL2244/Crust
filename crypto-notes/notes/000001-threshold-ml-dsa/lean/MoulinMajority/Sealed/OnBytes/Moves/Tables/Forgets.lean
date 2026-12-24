import MoulinMajority.Sealed.OnBytes.Moves.Tables.Whole
import MoulinMajority.Sealed.OnBytes.Tables.Swaps
/-! # A machine keeps the bytes of the mask for each name that it uses -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {T : Site} {K : MoulinMajority.Kem} {w : Pinned G} {N N' : List Made} {W : Wire G} {i : Party G} {a : Seat G}
/-! ## The walk through a step -/
def Noted (N : List Made) (h : Handle G) : Prop := h.1.old ≠ h.1.new → h.1 ∈ N
def Ringed (N : List Made) (κ : Ring G) : Prop := ∀ j, ∀ h ∈ κ j, Noted N h
abbrev Atomic (w : Pinned G) (parts : List Bytes) (ρ ρ' : ℕ) : Prop := (further (G := G) w.1 w.cx (fun _ => []) (.context parts ρ ρ')).isSome
def noteW (w : Pinned G) : (x : Wish G) → x.Ans → List Made → List Made
  | .context parts ρ ρ', y, N => if Atomic w parts ρ ρ' then ⟨List.ofFn y, ρ, ρ'⟩ :: N else N | _, _, N => N
/-- The hash of a committee is the one that stands. -/
def TrueW (w : Pinned G) : (x : Wish G) → x.Ans → Prop
  | .old _ (.hash x), y => ∀ ρ, (G.members ρ).Nonempty → x.raw = (cohort (G := G) ρ).raw → List.ofFn y = w.cx ρ | _, _ => True
def Walk (w : Pinned G) : Acts G β → List Made → (β → List Made → Prop) → Prop
  | .ret a, N, U => U a N
  | .draw _ k, N, U => ∀ b, Walk w (k b) N U
  | .ask x k, N, U => (isTask x ∨ Named' (Noted N) x) ∧ ∀ y, TrueW w x y → Walk w (k y) (noteW w x y N) U
variable {U : α → List Made → Prop} {U' : β → List Made → Prop}
theorem Walk.bind {p : Acts G α} {f : α → Acts G β} (h : Walk w p N U) (h' : ∀ a N, U a N → Walk w (f a) N U') : Walk w (p >>= f) N U' := by
  induction p generalizing N with
  | ret a => exact h' a N h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y t => ih y (h.2 y t)⟩
theorem note_same {x : Wish G} (h : Named' (Noted N) x) (y) : noteW w x y N = N := by cases x <;> first | rfl | exact h.elim
theorem Runs.walk {V : α → Prop} {p : Acts G α} {f : α → Acts G β} (h : Runs (Named' (Noted N)) V p) (h' : ∀ a, V a → Walk w (f a) N U') : Walk w (p >>= f) N U' := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨.inr h.1, fun y _ => (note_same (w := w) h.1 y).symm ▸ ih y (h.2 y)⟩
theorem Runs.walked {V : α → Prop} {p : Acts G α} (h : Runs (Named' (Noted N)) V p) (h' : ∀ a, V a → U a N) : Walk w p N U := bind_pure p ▸ h.walk h'
theorem Walk.ite {c : Prop} {_ : Decidable c} {p q : Acts G α} (h : c → Walk w p N U) (h' : ¬ c → Walk w q N U) : Walk w (if c then p else q) N U := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem Ringed.free {κ : Ring G} (h : Ringed N κ) : Free (Named' (Noted N)) κ := ⟨fun _ => h, fun j _ _ _ => h j, fun _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩
theorem Ringed.mono {κ : Ring G} (h : Ringed N κ) (s : N ⊆ N') : Ringed N' κ := fun j x m n => s (h j x m n)
def SeatOk (w : Pinned G) (N : List Made) (a : Seat G) : Prop :=
  Ringed N a.ring ∧ ∀ S key ρ', a.proc.t = .reshare S key ρ' → Atomic w a.proc.parts key.committee ρ'
def DeskOk (w : Pinned G) (N : List Made) (d : Desk G) : Prop := (∀ p, ∀ a ∈ d.procs p, SeatOk w N a) ∧ ∀ y ∈ d.named, Ringed N y.2.2.2
theorem DeskOk.mono {d : Desk G} (h : DeskOk w N d) (s : N ⊆ N') : DeskOk w N' d :=
  ⟨fun p a m => ⟨(h.1 p a m).1.mono s, (h.1 p a m).2⟩, fun y m => (h.2 y m).mono s⟩
theorem walk_context {t : Task G} {parts} (h : ∀ S key ρ', t = .reshare S key ρ' → Atomic w parts key.committee ρ') :
    Walk w (contextOf t parts) N fun cx N' => N ⊆ N' ∧ (t.committee ≠ target t → ⟨cx, t.committee, target t⟩ ∈ N') := by
  cases t with
  | reshare S key ρ' =>
    refine ⟨.inl rfl, fun y _ => ?_⟩
    show N ⊆ (if _ then _ else _) ∧ (_ → _ ∈ (if _ then _ else _))
    rw [if_pos (show Atomic w parts (Task.reshare S key ρ').committee (target (.reshare S key ρ')) from h _ _ _ rfl)]
    exact ⟨List.subset_cons_self .., fun _ => List.mem_cons_self⟩
  | _ => exact ⟨List.Subset.refl _, fun n => (n rfl).elim⟩
theorem walk_take (h : SeatOk w N a) (armed x) : Walk w (a.take i W armed x) N fun y N' => N ⊆ N' ∧ ∃ κ, Ringed N' κ ∧ Stays a κ y := by
  have F := h.1.free
  cases x with
  | layer x => exact (runs_layer F armed x).walked fun y u => ⟨List.Subset.refl _, _, h.1, u⟩
  | greet nonces cts list own =>
    refine Walk.ite (fun _ => ⟨.inr trivial, fun _ _ => Walk.ite (fun _ => ?_) fun _ => ?_⟩) fun _ => ⟨List.Subset.refl _, _, h.1, fun _ m => by cases m⟩
    · exact ⟨List.Subset.refl _, _, h.1, runs_drop (P := Any)⟩
    refine (F.any _).walk fun rid _ => (F.any _).walk fun th _ => (walk_context h.2).bind fun cx N' u => ?_
    have r : Ringed N' ⟨fun j => if j ∈ mates i a.proc.t then some (if i < j then (⟨cx, a.proc.t.committee, target a.proc.t⟩, a.sent j, cts j)
        else (⟨cx, a.proc.t.committee, target a.proc.t⟩, cts j, a.sent j)) else a.ring j, a.ring.new⟩ := fun j x m => by
      dsimp only at m
      split_ifs at m
      exacts [by cases m; exact u.2, by cases m; exact u.2, (h.1.mono u.1) j x m]
    exact (runs_needs (a := ⟨_, _, _, _⟩) r.free _ _).walk fun y _ => ⟨u.1, _, r, fun z m => by cases m; exact ⟨rfl, rfl, rfl, nofun⟩⟩
theorem walk_give {d : Desk G} (h : DeskOk w N d) (p x) : Walk w (d.give i W p x) N fun y N' => DeskOk w N' y.2 := by
  unfold Desk.give
  cases e : d.procs p with
  | none => exact h
  | some a =>
    refine (walk_take (h.1 p a e) _ x).bind fun r N' ⟨s, κ, k, u⟩ => ?_
    rcases r with _ | ⟨v, b, y⟩
    · exact h.mono s
    obtain ⟨e₁, e₂, e₃, e₄⟩ := u _ rfl
    refine ⟨fun q c m => ?_, fun z m => (List.mem_append.1 m).elim ((h.mono s).2 z) fun m => ?_⟩
    · by_cases n : q = p
      · subst n
        cases (update_self ..).symm.trans m
        exact ⟨e₁ ▸ k, fun S key ρ' t => e₃ ▸ (h.1 q a e).2 S key ρ' (e₂.symm.trans t)⟩
      · exact (h.mono s).1 q c ((update_of_ne n ..).symm.trans m)
    · obtain ⟨r, n, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m)
      exact fun j x m => (e₄ r n j).elim (fun v => by rw [v] at m; cases m) fun v => k j x (v ▸ m)
theorem holds_ring {d : Desk G} (h : DeskOk w N d) {t parts y} (e : d.holds i W t parts = some y) :
    Ringed N y.2 ∧ (W.shape parts t.committee (target t)).map (·.1) = some (bare t) := by
  obtain ⟨x, s, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
  refine ⟨?_, by rw [s, ← c]; rfl⟩
  split at e
  · split_ifs at e
    · obtain ⟨z, l, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
      obtain ⟨p, q, u, -⟩ := List.lookup_eq_some_iff.1 l
      cases e; exact h.2 (x.2, z) (by rw [u]; simp)
    · cases e; exact nofun
  · cases e; exact nofun
theorem walk_step {d : Desk G} (h : DeskOk w N d) {o} (b : ∀ p t s parts, o = .inr (.start p t s parts) → Brief parts ∧ Brief [encode parts]) :
    Walk w (d.step i (wire G) o) N fun y N' => DeskOk w N' y.2 := by
  rcases o with c | ⟨p, t, s, parts⟩ | ⟨p, p'⟩ | ⟨p, x⟩ | ⟨p, y⟩
  · cases c <;> exact h
  · simp only [Desk.step]
    split
    swap; · exact h
    rename_i y e
    obtain ⟨r, sh⟩ := holds_ring h e
    refine Walk.ite (fun c => ⟨.inr r, fun u hu => ⟨.inr r, fun v hv => Walk.ite (fun _ => h) fun n => ⟨.inr r, fun _ _ => ?_⟩⟩⟩) fun _ => h
    refine (runs_mapM _ fun _ => by exact ⟨trivial, fun _ => trivial⟩).walk fun _ _ => ⟨fun q a m => ?_, h.2⟩
    by_cases z : q = p
    swap; · exact h.1 q a ((update_of_ne z ..).symm.trans m)
    subst z
    cases (update_self ..).symm.trans m
    refine ⟨r, fun S key ρ' t' => ?_⟩
    dsimp only at t'; subst t'
    have n := of_decide_eq_true (not_not.1 n)
    have m₁ : (G.members key.committee).Nonempty := c.2.1.2.1.mono c.2.1.1
    have m₂ : (G.members ρ').Nonempty := c.2.1.2.2.2.2.2
    refine Option.isSome_iff_exists.2 ⟨_, if_pos ⟨S, ⟨0, 0, key.committee, 0, 0⟩, rfl, (b _ _ _ _ rfl).1, (b _ _ _ _ rfl).2, sh, m₁, m₂, n.1.trans (hu _ m₁ rfl),
      fun _ => ((if_pos rfl).mp n.2).2.trans (hv _ m₂ rfl)⟩⟩
  · show DeskOk w N (if _ then _ else _)
    split_ifs
    swap; · exact h
    refine ⟨fun q a m => ?_, h.2⟩
    by_cases z : q = p'
    · subst z; exact h.1 p a ((update_self q (d.procs p) d.procs).symm.trans m)
    · exact h.1 q a ((update_of_ne z ..).symm.trans m)
  · exact walk_give h p x
  · refine Runs.walk (V := Any) ?_ fun x _ => (walk_give h p x).bind fun _ _ u => u
    cases e : d.procs p
    exacts [trivial, runs_reads (h.1 p _ e).1.free y]

/-! ## One call at fixed tables -/
variable {g : (z : Veiled G) → Veiled.Ans G z} {l : Tops}
def Kept' (T : Site) (g : (z : Veiled G) → Veiled.Ans G z) (l : Tops) (N : List Made) : Prop :=
  (∀ x ∈ l, x.2 = T.top (g (.inr (block 62 x.1.cx 0))) x.1) ∧ ∀ m ∈ N, ∃ y, (m, y) ∈ l
abbrev keepsOn (T : Site) (w : Pinned G) (z : Oracle G) (l : Tops) := (keeping w z l).via (asVeiled T w)
abbrev dropsOn (T : Site) (w : Pinned G) (z : Oracle G) (l : Tops) : Veileds G (Oracle.Ans G z × Tops) := (·, l) <$> fromMask T w z
theorem plain_same (k : Kept' T g l N) {z} (h : Plainly (Noted N) z) : fixed g (keepsOn T w z l) = fixed g (dropsOn T w z l) := by
  rcases z with (z | z) | ⟨s, x, y, m, c, c'⟩ | _ | _ | _ | _ | _
  case inr.context => exact h.elim
  case inr.half =>
    have e : further (G := G) w.1 w.cx (fun m => (l.lookup m).getD []) (.half s x y (m, c, c')) =
        further (G := G) w.1 w.cx (T.top (g (.inr (block 62 m.cx 0)))) (.half s x y (m, c, c')) := by
      by_cases n : m.old = m.new
      · simp only [further, if_pos n]
      obtain ⟨v, u⟩ := k.2 m (h n)
      have : (l.lookup m).getD [] = T.top (g (.inr (block 62 m.cx 0))) m := by
        cases q : l.lookup m with
        | none => exact absurd (beq_self_eq_true m) (by simpa using List.lookup_eq_none_iff.1 q _ u)
        | some v => obtain ⟨p, p', rfl, -⟩ := List.lookup_eq_some_iff.1 q; exact k.1 (m, v) (by simp)
      simp only [further, this]
    exact congrArg (fun o : Option Fun => fixed g ((·, l) <$> open' (Prog.via (pinLeft T w) (o.elim (.ask (.inr (.inr (.inr (.half s x y (m, c, c'))))) .ret)
      fun f => (fun v => cutMore (G := G) (.half s x y (m, c, c')) (bytesOf f v)) <$> fn f)))) e
  all_goals rfl
theorem serve_plain (k : Kept' T g l N) {q : Prog (Oracle G) (Oracle.Ans G) β} (h : Runs (Plainly (Noted N)) Any q) :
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
theorem manned_of {ρ} (h : (G.members ρ).Nonempty) : ρ ∈ univ.image G.committee := let ⟨j, m⟩ := h; mem_image.2 ⟨j, mem_univ _, (mem_filter.1 m).2⟩
theorem flat_length {pk : Party G → Bytes} (h : ∀ j, (pk j).length = 1568) (l : List (Party G)) : (l.flatMap pk).length = 1568 * l.length := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; omega
variable (hG : G.Ok) (hT : ∀ ρ, (T.context ρ).length = 96) (hw : w.Good)
include hG hT hw in
theorem bytes_brief (ρ) : Brief [T.bytes w.1 ρ] := ⟨by simp, fun p m => by
  cases List.mem_singleton.1 m
  have := few_members hG ρ
  simp only [Site.bytes, List.length_append, List.length_map, List.length_cons, List.length_nil, flat_length hw.1, hT, length_sort]; omega⟩
set_option exponentiation.threshold 2100 in
include hG hT hw in
theorem cohort_one {ρ ρ' : Manned G} (e : T.cohortIn w.1 ρ = T.cohortIn w.1 ρ') : ρ = ρ' := by
  have e := Byte.encode_inj _ _ (encode_short (by simp) fun p m => (List.mem_cons.1 m).elim (fun u => u ▸ (by decide +kernel : (label "cohort").length < 2 ^ 64))
    ((bytes_brief hG hT hw ρ).2 p)) (Fun.hash.inj e)
  have first (ρ : Manned G) : ∃ j r, G.committee j = ρ ∧ (T.bytes w.1 ρ).drop 3 = w.1 j ++ r := by
    obtain ⟨j, -, u⟩ := mem_image.1 ρ.2
    cases s : (G.members ρ).sort (· ≤ ·) with
    | nil => have : j ∈ (G.members ρ).sort (· ≤ ·) := (mem_sort _).2 (mem_filter.2 ⟨mem_univ _, u⟩); rw [s] at this; cases this
    | cons k r =>
      have : k ∈ G.members ρ := (mem_sort (· ≤ ·)).1 (s ▸ List.mem_cons_self)
      exact ⟨k, r.flatMap w.1 ++ T.context ρ, (mem_filter.1 this).2, by rw [Site.bytes, s, List.flatMap_cons, List.append_assoc, List.append_assoc]; rfl⟩
  obtain ⟨j, r, a, b⟩ := first ρ; obtain ⟨j', r', a', b'⟩ := first ρ'
  rw [(List.cons.inj (List.cons.inj e).2).1, b'] at b
  exact Subtype.ext (a.symm.trans ((congrArg _ (hw.2.1 (List.append_inj b ((hw.1 _).trans (hw.1 _).symm)).1).symm).trans a'))
include hG hT hw in
theorem cohort_value {ρ} (h : (G.members ρ).Nonempty) : fromMask T w (.inl (.inr (.hash (cohort (G := G) ρ).raw))) = pure (w.2 ⟨ρ, manned_of h⟩) := by
  have no (n : ℕ) : List.replicate n (0 : Fin 256) ≠ text "sealed" := fun e => by
    have : (0 : Fin 256) ∈ text "sealed" := e ▸ List.mem_replicate.2 ⟨fun z => by subst z; revert e; decide +kernel, rfl⟩
    revert this; decide +kernel
  have e : T.input w.1 (.hash (cohort (G := G) ρ).raw) = some (T.cohortIn w.1 ρ) := by
    refine (if_neg fun u => no ρ (Option.some.inj u.2)).trans ?_
    simp only [List.headD_cons, List.length_replicate]
    exact if_pos ⟨trivial, trivial, h, bytes_brief hG hT hw ρ⟩
  have c : ∃ ρ' : Manned G, T.cohortIn w.1 ρ' = T.cohortIn w.1 ρ := ⟨⟨ρ, manned_of h⟩, rfl⟩
  have p : pinLeft T w (.inr (.inl (T.cohortIn w.1 ρ))) = .ret (ofBytes (T.cohortIn w.1 ρ) (nth (w.2 ⟨ρ, manned_of h⟩))) :=
    (dif_pos c).trans (by rw [cohort_one hG hT hw (ρ' := ⟨ρ, manned_of h⟩) c.choose_spec]; rfl)
  refine (congrArg (fun o : Option Fun => open' (Prog.via (pinLeft T w) (o.elim (.ask (.inr (.inr (.inl (.hash (cohort (G := G) ρ).raw)))) .ret)
    fun f => (fun v => cutSpot (G := G) (.hash (cohort (G := G) ρ).raw) (bytesOf f v)) <$> fn f))) e).trans ?_
  show open' (pinLeft T w (.inr (.inl (T.cohortIn w.1 ρ))) >>= _) = _
  rw [p]
  exact congrArg Prog.ret (funext fun k => (dif_pos k.2).trans (dif_pos k.2))
include hw in
theorem task_here {parts ρ ρ'} (h : Atomic w parts ρ ρ') : taskAt w (hashIn "task" parts) = some (ρ, ρ') := by
  obtain ⟨b, s⟩ := task_some h
  obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨parts', b', u, v⟩ := task_form e
  cases (List.cons.inj (task_inj b (Fun.hash.inj u))).2
  obtain ⟨f, q⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨-, S, key, rfl, n⟩ := context_form q
  obtain ⟨-, S', key', c, n'⟩ := context_form v
  have same {x y} (m : (G.members x).Nonempty) (m' : (G.members y).Nonempty) (e : w.cx x = w.cx y) : x = y := by
    rw [Pinned.cx, Pinned.cx, dif_pos (manned_of m), dif_pos (manned_of m')] at e
    exact congrArg Subtype.val (hw.2.2 (List.ofFn_injective e))
  rw [e]
  exact congrArg some (Prod.ext (c ▸ same n'.2.2.2.1 n.2.2.2.1 (n'.2.2.2.2.2.1.symm.trans n.2.2.2.2.2.1))
    (same n'.2.2.2.2.1 n.2.2.2.2.1 ((n'.2.2.2.2.2.2 rfl).symm.trans (n.2.2.2.2.2.2 rfl))))
theorem block_ofFn (y : Low) : block 62 (List.ofFn y) 0 = y := funext fun k =>
  (List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega)).trans ((List.getElem_ofFn ..).trans (congrArg y (Fin.ext (by simp))))
theorem ofFn_getD {n : ℕ} (y : Bytes) (h : y.length = n) : List.ofFn (fun k : Fin n => y.getD k 0) = y :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun k a b => (List.getElem_ofFn ..).trans (List.getD_eq_getElem _ _ b)
include hw in
theorem context_both {parts ρ ρ'} (h : Atomic w parts ρ ρ') : ∃ y : Low,
    fixed g (keepsOn T w (.inr (.context parts ρ ρ')) l) = .pure (y, l ++ [(⟨List.ofFn y, ρ, ρ'⟩, T.top (g (.inr y)) ⟨List.ofFn y, ρ, ρ'⟩)]) ∧
    fixed g (fromMask T w (.inr (.context parts ρ ρ'))) = .pure y := by
  let y := lowOf (hashIn "task" parts) (g (.inl (.inr (.inl (hashIn "task" parts)))))
  refine ⟨y, ?_, ?_⟩
  · rw [keepsOn, keeping, if_pos h]
    show fixed g (veiledFn T w (hashIn "task" parts) >>= _) = _
    simp only [veiledFn, task_here hw h]
    have e : List.ofFn (show Dig from masked T (hashIn "task" parts) (ρ, ρ') y (g (.inr y))) = T.top (g (.inr y)) ⟨List.ofFn y, ρ, ρ'⟩ ++ List.ofFn y :=
      ofFn_getD (n := 64) _ (by rw [List.length_append, List.length_ofFn]; rfl)
    refine congrArg PMF.pure (Prod.ext (funext fun k => (dif_pos (show k.val + 2 < 64 by omega)).trans ?_) ?_)
    · exact (List.getD_eq_getElem (List.ofFn y) 0 (by rw [List.length_ofFn]; exact k.2)).trans (List.getElem_ofFn ..)
    · exact congrArg (fun v : Bytes => l ++ [((⟨v.drop 2, ρ, ρ'⟩ : Made), v.take 2)]) e
  · obtain ⟨f, q⟩ := Option.isSome_iff_exists.1 h
    obtain rfl := (context_form q).1
    refine (congrArg (fun o : Option Fun => fixed g (open' (Prog.via (pinLeft T w) (o.elim (.ask (.inr (.inr (.inr (.context parts ρ ρ')))) .ret)
      fun f => (fun v => cutMore (G := G) (.context parts ρ ρ') (bytesOf f v)) <$> fn f)))) q).trans ?_
    show fixed g (open' (pinLeft T w (.inr (.inl (hashIn "task" parts))) >>= _)) = _
    rw [pin_task (task_some h).1]; rfl
variable {spare : Party G → Dig} {hedge : Dig}
include hG hT hw in
theorem one_wish (k : Kept' T g l N) {x : Wish G} (h : isTask x ∨ Named' (Noted N) x) (b) {F F' : (x.Ans × RealKem.Purse G) × Tops → ℝ≥0∞}
    (next : ∀ y l', TrueW w x y.1 → Kept' T g l' (noteW w x y.1 N) → F (y, l') ≤ F' (y, [])) :
    avg (fixed g (((Wish.real i spare hedge x).serve (RealKem.Purse.use K i) b).serve (keepsOn T w) l)) F ≤
      avg (fixed g (((Wish.real i spare hedge x).serve (RealKem.Purse.use K i) b).serve (dropsOn T w) [])) F' := by
  rw [serve_drops, fixed_map, avg_map]
  rcases h with h | h
  · cases x <;> try cases h
    rename_i parts ρ ρ'
    show avg (fixed g (keepsOn T w (.inr (.context parts ρ ρ')) l >>= _)) _ ≤ avg (fixed g (fromMask T w (.inr (.context parts ρ ρ')) >>= _)) _
    rw [fixed_bind, fixed_bind]
    by_cases c : Atomic w parts ρ ρ'
    · obtain ⟨y, e, e'⟩ := context_both (T := T) (g := g) (l := l) hw c
      rw [e, e', PMF.pure_bind, PMF.pure_bind]
      refine (avg_pure ..).trans_le ((next (y, b) _ trivial ⟨fun z m => (List.mem_append.1 m).elim (k.1 z) fun m => ?_, fun z m => ?_⟩).trans_eq (avg_pure (y, b) (F' ∘ (·, []))).symm)
      · cases List.mem_singleton.1 m; dsimp only; rw [block_ofFn]
      · rcases List.mem_cons.1 ((if_pos c).subst (motive := (z ∈ ·)) m) with rfl | m
        exacts [⟨_, List.mem_append_right _ List.mem_cons_self⟩, (k.2 z m).imp fun _ => List.mem_append_left _]
    · have : keepsOn T w (.inr (.context parts ρ ρ')) l = (·, l) <$> fromMask T w (.inr (.context parts ρ ρ')) := by rw [keepsOn, keeping, if_neg c]; rfl
      rw [this, fixed_map, PMF.bind_map, avg_bind, avg_bind]
      exact avg_le_avg fun y _ => (avg_pure ..).trans_le ((next (y, b) l trivial ((if_neg c).symm.subst (motive := Kept' T g l) k)).trans_eq (avg_pure (y, b) (F' ∘ (·, []))).symm)
  rw [serve_plain k (runs_real spare hedge h b), avg_map]
  refine avg_le_avg fun y m => next y l ?_ ((note_same h _).symm ▸ k)
  rcases x with ⟨κ, x⟩ | _ | _ | _ | _ | _
  · cases x <;> try trivial
    rename_i x
    intro ρ n e
    replace m : y ∈ (fixed g (fromMask T w (.inl (.inr (.hash x.raw))) >>= fun v => pure (v, b))).support := m
    rw [e, cohort_value hG hT hw n] at m
    cases (PMF.mem_support_pure_iff ..).1 m
    rw [Pinned.cx, dif_pos (manned_of n)]
  all_goals trivial
include hG hT hw in
theorem walk_served (p : Acts G β) : ∀ {b l N} {U : β → List Made → Prop} {F F' : (β × RealKem.Purse G) × Tops → ℝ≥0∞}, Walk w p N U → Kept' T g l N →
    (∀ y l' N', U y.1 N' → Kept' T g l' N' → F (y, l') ≤ F' (y, [])) →
    avg (fixed g (((p.via (Wish.real i spare hedge)).serve (RealKem.Purse.use K i) b).serve (keepsOn T w) l)) F ≤
      avg (fixed g (((p.via (Wish.real i spare hedge)).serve (RealKem.Purse.use K i) b).serve (dropsOn T w) [])) F' := by
  induction p with
  | ret a => exact fun h k next => (avg_pure ..).trans_le ((next (a, _) _ _ h k).trans_eq (avg_pure ..).symm)
  | draw q f ih => exact fun h k next => (avg_bind ..).trans_le ((avg_le_avg fun y _ => ih y (h y) k next).trans_eq (avg_bind ..).symm)
  | ask x f ih =>
    intro b l N U F F' h k next
    show avg (fixed g (Prog.serve _ (Prog.serve _ (Wish.real i spare hedge x >>= _) b) l)) F ≤ avg (fixed g (Prog.serve _ (Prog.serve _ (Wish.real i spare hedge x >>= _) b) [])) F'
    rw [Common.serve_seq, Common.serve_seq, Common.serve_seq, fixed_bind, fixed_bind, avg_bind, avg_bind]
    exact one_wish hG hT hw k h.1 b fun y l' t k' => ih y.1 (h.2 y.1 t) k' next

/-! ## The run -/
def Alike (T : Site) (K : MoulinMajority.Kem) (w : Pinned G) (g : (z : Veiled G) → Veiled.Ans G z) (c c' : Config (onBytes T K G)) : Prop :=
  c.log = c'.log ∧ c.shared = c'.shared ∧ ∀ i, c'.state i = ((c.state i).1, []) ∧ ∃ N, Kept' T g (c.state i).2 N ∧ DeskOk w N (c.state i).1.1.2
theorem ordered_brief (l x) : Leaves (fun o => ∀ p t s parts, o = .inr (.start p t s parts) → Brief parts ∧ Brief [encode parts]) (ordered w i l x) := by
  rcases x with c | b
  · exact nofun
  refine Rule.leaves_bind (order_leaves i l b) fun o h p t s parts e => ?_
  cases e
  obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, -, h, u, v, -⟩ := h <;> cases h
  exact ⟨u, v⟩
include hG hT hw in
theorem answer_le (x) {c c' : Config (onBytes T K G)} (h : Alike T K w g c c') {F F' : _ → ℝ≥0∞} (next : ∀ r d d', Alike T K w g d d' → F (r, d) ≤ F' (r, d')) :
    avg (fixed g (answering T K w (veiled T w) (keepsOn T w) x c)) F ≤ avg (fixed g (answering T K w (veiled T w) (dropsOn T w) x c')) F' := by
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
    refine walk_served hG hT hw _ (walk_step d (leaves_at (leaves_via (ordered_brief _ x) _) o m)) k fun y l' N' u k' => next _ _ _ ⟨rfl, rfl, fun j => ?_⟩
    by_cases q : j = i
    · subst q; simp only [stepped, update_self]; exact ⟨trivial, N', k', u⟩
    · simp only [stepped]
      rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact e j
theorem ending_le (win : Goal (layered (wire G)) α) (a) {c c' : Config (onBytes T K G)} (h : Alike T K w g c c') :
    fixed g (ending T K w (veiled T w) win a c) True ≤ fixed g (ending T K w (veiled T w) win a c') True := by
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
theorem forgets : Forgets := fun G T K α win A hG hT => by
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
  have run (p : Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply α) : ∀ d d', Alike T K w g d d' →
      avg (fixed g (p.serve (answering T K w (veiled T w) (keepsOn T w)) d)) (fun r => fixed g (ending T K w (veiled T w) win r.1 r.2) True) ≤
      avg (fixed g (p.serve (answering T K w (veiled T w) (dropsOn T w)) d')) fun r => fixed g (ending T K w (veiled T w) win r.1 r.2) True := by
    induction p with
    | ret a => exact fun d d' h => (avg_pure ..).trans_le ((ending_le win a h).trans_eq
        (avg_pure (a, d') fun r => fixed g (ending T K w (veiled T w) win r.1 r.2) True).symm)
    | draw q k ih => exact fun d d' h => (avg_bind ..).trans_le ((avg_le_avg fun b _ => ih b d d' h).trans_eq (avg_bind ..).symm)
    | ask y k ih =>
      intro d d' h
      show avg (fixed g (answering T K _ _ _ y d >>= _)) _ ≤ avg (fixed g (answering T K _ _ _ y d' >>= _)) _
      rw [fixed_bind, fixed_bind, avg_bind, avg_bind]
      exact answer_le hG hT hw y h fun r e e' h => ih r e e' h
  show fixed g (_ >>= _) True ≤ fixed g (_ >>= _) True
  rw [fixed_bind, fixed_bind, PMF.bind_apply, PMF.bind_apply]
  exact run _ _ _ ⟨rfl, rfl, fun i => ⟨rfl, [], ⟨nofun, nofun⟩, nofun, nofun⟩⟩
end MoulinMajority.Sealed.OnBytes.Moves.Making
