import MoulinUnaided.Proof.Join.Boxed
import MoulinUnaided.Proof.Whole.Channels.PadBox
import MoulinUnaided.Proof.Whole.Channels.PadMove
open Moulin.Engine MoulinUnaided.Box MoulinUnaided.Join
noncomputable section
namespace MoulinUnaided.Whole.PadLayer
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open scoped ENNReal
open Moulin.Engine (Task Tossed)
open Common.Hop (val)
open Common.Hop (leaves_bind leaves_true leaves_map)
open Shared.Gauss.Tool.Hyb (avg_bind' avg_map avg_const val_ret val_draw val_ask)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α β γ : Type} {s s' : Box.State G} {a b : Request G} {r c : ℕ} {j : Box.Party G} {u : Box.Run G} {L : Box.Seen G}
  {x : Call G} {m : Msg} {y : Option Msg} {d : Key G}

abbrev Tb := Tab Ora.Ans
def upon (p : X β) (T : Tb) (F : β → Tb → ℝ≥0∞) : ℝ≥0∞ := avg (lazyT Ora.law p T) fun r => F r.1 r.2
variable (T : Tb)
theorem upon_pure (b : β) (F) : upon (pure b) T F = F b T := avg_pure _ _
theorem upon_bind (p : X γ) (f : γ → X β) (F) : upon (p >>= f) T F = upon p T fun b T => upon (f b) T F := by
  rw [upon, lazyT_bind, avg_bind']; rfl
theorem upon_map (f : γ → β) (p : X γ) (F) : upon (f <$> p) T F = upon p T fun b => F (f b) := by rw [upon, lazyT_map, avg_map]; rfl
theorem upon_sample (p : PMF β) (F) : upon (sample p) T F = avg p fun b => F b T :=
  (avg_bind' _ _ _).trans (congrArg _ (funext fun _ => avg_pure _ _))
theorem leaves_of_map {Q : Type} {R : Q → Type} {P : β → Prop} {f : γ → β} {p : Prog Q R γ} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := leaves_bind h fun _ h => h
theorem mem_of_leaves {P : β → Prop} {p : X β} (h : Leaves P p) : ∀ T, ∀ r ∈ (lazyT Ora.law p T).support, P r.1 := by
  induction p with
  | ret a => intro T r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  | draw q k ih => intro T r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) T r hb
  | ask z k ih =>
    intro T r hr
    rcases e : T z with _ | v
    · rw [lazyT_ask_none k e] at hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) _ r hb
    · rw [lazyT_ask_some k e] at hr; exact ih v (h v) T r hr
theorem upon_congr {P : β → Prop} {p : X β} (h : Leaves P p) {F F' : β → Tb → ℝ≥0∞} (e : ∀ b T, P b → F b T = F' b T) :
    upon p T F = upon p T F' := avg_congr fun r hr => e _ _ (mem_of_leaves h T r hr)
def kern' {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → X (R x × σ)) (x : Q) (z : σ × Tb) : PMF (R x × σ × Tb) :=
  (lazyT Ora.law (h x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
theorem avg_kern' {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → X (R x × σ)) (x z F) :
    avg (kern' h x z) F = upon (h x z.1) z.2 fun r T => F (r.1, r.2, T) := avg_map ..

def senders (s : Box.State G) (d : Key G) : Finset (Box.Party G) := univ.filter fun j =>
  s.runs[d.2.1]?.map Run.parties = some d.1 ∧ ∃ a ∈ s.requests, a.party = j ∧ a.run = d.2.1 ∧ d.2.2 ∈ steps a
theorem Good.senders_subset (I : Good s) : senders s d ⊆ d.1 \ G.C := fun j hj => by
  obtain ⟨-, h, a, ha, rfl, e, -⟩ := mem_filter.1 hj
  obtain ⟨P, key, h1, h2⟩ := (I.shape a ha).run
  rw [← e, h1] at h; cases h; exact h2
theorem Waved.mem (W : Waved x s m s' c b y) {p : Request G → Prop} :
    ((∃ a ∈ s'.requests, p a) ↔ p b ∨ ∃ c' ≠ c, ∃ a, s.requests[c']? = some a ∧ p a) ∧
    ((∃ a ∈ s.requests, p a) ↔ (∃ a ∈ s.requests[c]?, p a) ∨ ∃ c' ≠ c, ∃ a, s.requests[c']? = some a ∧ p a) := by
  simp only [List.mem_iff_getElem?]
  refine ⟨⟨fun ⟨a, ⟨i, hi⟩, h⟩ => ?_, ?_⟩, fun ⟨a, ⟨i, hi⟩, h⟩ => ?_, ?_⟩
  · by_cases e : i = c
    exacts [.inl (Option.some.inj (hi.symm.trans (e ▸ W.here)) ▸ h), .inr ⟨i, e, a, W.other i e ▸ hi, h⟩]
  · rintro (h | ⟨i, e, a, hi, h⟩)
    exacts [⟨b, ⟨c, W.here⟩, h⟩, ⟨a, ⟨i, (W.other i e).trans hi⟩, h⟩]
  · by_cases e : i = c
    exacts [.inl ⟨a, e ▸ hi, h⟩, .inr ⟨i, e, a, hi, h⟩]
  · rintro (⟨a, hi, h⟩ | ⟨i, -, a, hi, h⟩)
    exacts [⟨a, ⟨c, hi⟩, h⟩, ⟨a, ⟨i, hi⟩, h⟩]
theorem Waved.shape (W : Waved x s m s' c b y) : Shape s' b := W.good.shape b (List.mem_of_getElem? W.here)
theorem Waved.mem_senders (W : Waved x s m s' c b y) (hu : s.runs[b.run]? = some u) :
    j ∈ senders s' d ↔ j ∈ senders s d ∨ y.isSome ∧ j = b.party ∧ d = (u.parties, b.run, b.seen) := by
  obtain ⟨P, r, L⟩ := d
  simp only [senders, mem_filter, mem_univ, true_and, W.runs, W.mem.1, W.mem.2, W.steps, List.mem_append, Prod.mk.injEq]
  constructor
  · rintro ⟨h, ⟨rfl, rfl, h' | h'⟩ | h'⟩
    · rcases e : s.requests[c]? with _ | a <;> rw [e] at h'
      · cases h'
      · exact .inl ⟨h, .inl ⟨a, rfl, (W.old a e).1, (W.old a e).2, h'⟩⟩
    · cases y; · cases h'
      rw [hu] at h; cases h; exact .inr ⟨rfl, rfl, rfl, rfl, by simpa using h'⟩
    · exact .inl ⟨h, .inr h'⟩
  · rintro (⟨h, ⟨a, e, rfl, rfl, h'⟩ | h'⟩ | ⟨h, rfl, rfl, rfl, rfl⟩)
    · exact ⟨h, .inl ⟨(W.old a e).1.symm, (W.old a e).2.symm, .inl (by rw [e]; exact h')⟩⟩
    · exact ⟨h, .inr h'⟩
    · cases y; · cases h
      exact ⟨by rw [hu]; rfl, .inl ⟨rfl, rfl, .inr (by simp)⟩⟩
theorem Waved.alone (W : Waved x s m s' c b y) {c'} (ha : s'.requests[c']? = some a) (e₁ : a.party = b.party) (e₂ : a.run = b.run)
    (h : b.seen ∈ PadLayer.steps a) : c' = c := by
  have e : root b.seen = b.start := by
    have := W.shape.root_start.1
    cases W.shape.form <;> rename_i h1 _ _ _ <;> rw [h1] <;> exact this
  exact W.good.same ha W.here e₁ e₂ (((W.good.shape a (List.mem_of_getElem? ha)).of_step h).1.symm.trans e)
theorem Waved.fresh' (W : Waved x s m s' c b y) {P} : b.party ∉ senders s (P, b.run, b.seen) := fun h => by
  obtain ⟨-, -, h⟩ := mem_filter.1 h
  rcases W.mem.2.1 h with ⟨a, e, -, -, h⟩ | ⟨c', hc, a, e, e₁, e₂, h⟩
  exacts [W.fresh (by rw [e]; exact h), hc (W.alone ((W.other c' hc).trans e) e₁ e₂ h)]
theorem Waved.run (W : Waved x s m s' c b y) : ∃ u, s.runs[b.run]? = some u ∧ b.party ∈ u.parties \ G.C ∧
    trip x (some m) s' = y.map fun y => ((u.parties, b.run, b.seen), b.party, vec (field b.seen y)) := by
  obtain ⟨P, key, h1, h2⟩ := W.shape.run
  refine ⟨.batch P key, W.runs ▸ h1, h2, ?_⟩
  have := W.moved id
  rw [List.map_id] at this
  simp only [trip, this, h1, id, Option.bind_eq_bind, Option.bind_some, W.due]
  cases y <;> rfl
theorem trip_put {o} (h : o = none ∨ ∀ (β : Type) (l : List β), moved x l = none) : trip x o s = none := by
  rcases h with rfl | h
  · simp [trip]
  · simp [trip, h]

def Started (t : Moulin.Engine.Task (eng G)) (s s' : Box.State G) : Prop := ∃ (u : Box.Run G) (st : Box.Party G → Stage G),
  s'.runs = s.runs ++ [u] ∧ u.parties = t.old ∧
  s'.requests = s.requests ∧ s'.tags = s.tags ∧
  s'.place = update s.place s.runs.length (fun j => ⟨[], if j ∈ G.C then .idle else st j⟩) ∧
  ∀ P key, u = .batch P key → #P ≤ 128 ∧ ∀ j ∉ P, st j = .idle
abbrev W (G : Box.Setup) := Box.State G × Tossed (eng G)
theorem gate_went (rid a u out) (w : W G) : Leaves (fun r => r.2.2 = w.2 ∧ (r = (none, w) ∨ r.1.isSome ∧ Started a.t w.1 r.2.1))
    (Join.answer (.gate rid a u out) w) := by
  rw [Join.answer]
  unfold Join.translate
  dsimp only
  split <;> rename_i hk
  · rw [Join.serve_call, Box.answer]
    rcases (synced w).canKeygen _ with _ | ⟨h, o⟩
    · exact ⟨rfl, .inl rfl⟩
    · exact fun _ _ => ⟨rfl, .inr ⟨rfl, _, _, rfl, by rw [Task.old, hk]; rfl, rfl, rfl, rfl, nofun⟩⟩
  · split_ifs
    swap; · exact ⟨rfl, .inl rfl⟩
    rw [Join.serve_call, Box.answer]
    rcases e : (synced w).canBatch _ _ _ _ with _ | ⟨h, o⟩
    · exact ⟨rfl, .inl rfl⟩
    refine fun _ _ _ _ => ⟨rfl, .inr ⟨rfl, _, _, rfl, by rw [Task.old, hk]; rfl, rfl, rfl, rfl,
      fun P key e' => ?_⟩⟩
    cases e'
    simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
    obtain ⟨_, -, _, -, e, -⟩ := e
    exact ⟨e.2.2.1.trans (by cases G.cls _ <;> decide), fun j hj => if_neg hj⟩
  · split_ifs
    swap; · exact ⟨rfl, .inl rfl⟩
    rw [Join.serve_call, Box.answer]
    rcases (synced w).canReshare _ _ _ with _ | ⟨h, o⟩
    · exact ⟨rfl, .inl rfl⟩
    · exact fun _ _ _ => ⟨rfl, .inr ⟨rfl, _, _, rfl, by rw [Task.old, hk]; rfl, rfl, rfl, rfl, nofun⟩⟩
theorem Good.run_lt (I : Good s) (ha : a ∈ s.requests) : a.run < s.runs.length :=
  let ⟨_, _, h, _⟩ := (I.shape a ha).run; (List.getElem?_eq_some_iff.1 h).1
theorem Started.good {t} (h : Started t s s') (I : Good s) : Good s' ∧ senders s' = senders s := by
  obtain ⟨u, st, h1, -, h2, h3, h4, h5⟩ := h
  refine ⟨I.start h1 h2 h3 h4 h5, funext fun d => filter_congr fun j _ => ?_⟩
  rw [h2]
  exact and_congr_left fun ⟨a, ha, _, e, _⟩ => by rw [h1, List.getElem?_append_left (e ▸ I.run_lt ha)]

def firsts (t : Moulin.Engine.Task (eng G)) (f : Box.Party G → Option First) (π : Streams G (Long × Vec 5 Fq)) (j : Box.Party G) : Option Long :=
  if j ∈ t.old \ G.C then some ((f j).elim 0 (fun x => vec (opening t x)) + pad (fun a b => (π a b).1) t.old j) else none
abbrev Base (x : Join.Ask G) := Reply x × Option (Key G × Box.Party G × Long)
def base : (x : Join.Ask G) → W G → X (Base x × W G)
  | .up ⟨.unpad _, _⟩, w => pure (((none, none), none), w)
  | .up ⟨.net r j y, h⟩, w => (fun o => (((o.1, none), trip (.net r j y) o.1 o.2.1), o.2)) <$> Join.answer (.up ⟨.net r j y, h⟩) w
  | .up ⟨.turn c y, h⟩, w => (fun o => (((o.1, none), trip (.turn c y) o.1 o.2.1), o.2)) <$> Join.answer (.up ⟨.turn c y, h⟩) w
  | .up x, w => (fun o => (((o.1, none), none), o.2)) <$> Join.answer (.up x) w
  | .coin ρ v, w => (fun o => ((o.1, none), o.2)) <$> Join.answer (.coin ρ v) w
  | .gate rid a u out, w => Join.answer (.gate rid a u out) w >>= fun o => o.1.elim (pure ((none, none), o.2)) fun f =>
    (fun π => ((some (firsts a.t f π), none), o.2)) <$> sample (unif _)
def keyOf (x : Join.Ask G) (b : Base x) : Option (Key G × Box.Party G) := b.2.map fun y => (y.1, y.2.1)
def shows : (x : Join.Ask G) → Base x → Option Long → Reply x
  | .up ⟨.net .., _⟩, (_, some y), some p | .up ⟨.turn .., _⟩, (_, some y), some p => (some .quiet, some (y.2.2 + p))
  | _, b, _ => b.1
def Fine (s : Box.State G) (k : Option (Key G × Box.Party G × Long)) (s' : Box.State G) : Prop := Good s' ∧ k.elim (senders s' = senders s)
  fun y => y.2.1 ∈ y.1.1 \ G.C ∧ y.2.1 ∉ senders s y.1 ∧ senders s' = update (senders s) y.1 (insert y.2.1 (senders s y.1))
theorem Put.fine (h : Put s s') (I : Good s) : Fine s none s' := ⟨I.put h, show senders s' = senders s by unfold senders; rw [h.runs, h.waves]⟩
theorem Went.fine {o} (h : Went x s o) (I : Good s) : Fine s (trip x o.1 o.2) o.2 := by
  rcases h with ⟨h, h'⟩ | ⟨m, c, b, y, e, V⟩
  · rw [trip_put h']; exact h.fine I
  obtain ⟨u, hu, hj, ht⟩ := V.run
  rw [e, ht]
  refine ⟨V.good, ?_⟩
  cases y
  · exact funext fun d => Finset.ext fun j => by simp [V.mem_senders hu]
  · refine ⟨hj, V.fresh', funext fun d => Finset.ext fun j => ?_⟩
    rw [V.mem_senders hu]
    by_cases hd : d = (u.parties, b.run, b.seen)
    · subst hd; simp [or_comm]
    · simp [update_of_ne hd, hd]
theorem base_fine (x : Join.Ask G) (w : W G) (I : Good w.1) : Leaves (fun r => Fine w.1 r.1.2 r.2.1) (base x w) := by
  have same := Put.refl.fine I
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · cases x with
    | ora z => exact fun _ => same
    | look => exact same
    | unpad c => exact same
    | net r j y => exact leaves_of_map (leaves_of_map (leaves_mono (went_net I r j y) fun _ h => h.fine I))
    | turn c y => exact leaves_of_map (leaves_of_map (leaves_mono (went_wave I c y) fun _ h => h.fine I))
    | relay r j L => exact leaves_of_map (leaves_of_map (leaves_mono (put_relay I r j L) fun _ h => h.fine I))
    | _ => exact h.elim
  · rw [base, Join.answer]; split_ifs; exacts [fun _ => same, same]
  · refine leaves_bind (gate_went rid a u out w) fun o ⟨_, h⟩ => ?_
    rcases h with rfl | ⟨h, h'⟩
    · exact same
    · obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 h
      rw [e]; exact fun _ => h'.good I
theorem once : Once (kern' base) keyOf (fun d : Key G => d.1) (fun z => Good z.1.1) fun z => senders z.1.1 := by
  have f (x) (z : W G × Tb) (I : Good z.1.1) (r) (hr : r ∈ (kern' base x z).support) : Fine z.1.1 r.1.2 r.2.1.1 := by
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact mem_of_leaves (base_fine x z.1 I) _ q hq
  refine ⟨fun x z I r hr => (f x z I r hr).1, fun x z I r hr e => ?_, fun x z I r hr y e => ?_⟩
  · have := (f x z I r hr).2; rwa [Option.map_eq_none_iff.1 e] at this
  · obtain ⟨y', e', rfl⟩ := Option.map_eq_some_iff.1 e
    have := (f x z I r hr).2; rw [e'] at this
    exact ⟨this.1, this.2.1, I.senders_subset, this.2.2⟩
theorem answer_eq (x : Join.Ask G) (z : State G) (F : Reply x × (W G × Tb) × (Key G → Option (Streams G Long)) → ℝ≥0∞) :
    avg (kern' answer x (z, T)) (fun r => F (r.1, (r.2.1.w, r.2.2), r.2.1.pads)) =
      avg (via (kern' base) keyOf shows (eager fun d => d.1) x ((z.w, T), z.pads)) F := by
  rw [via, avg_bind', avg_kern', avg_kern']
  have step (x : Call G) (o : Option Msg × W G) (T) (F : (Option Msg × Option Long) × (W G × Tb) × _ → ℝ≥0∞)
      (sh : Option Long → Option Msg × Option Long) (h0 : sh none = (o.1, none))
      (h1 : ∀ y p, trip x o.1 o.2.1 = some y → sh (some p) = (some .quiet, some (y.2.2 + p))) :
      upon (z.stepped x o) T (fun r T => F (r.1, (r.2.w, T), r.2.pads)) =
      avg (((trip x o.1 o.2.1).map fun y => (y.1, y.2.1)).elim (.pure (sh none, (o.2, T), z.pads)) fun y =>
        (eager (fun d => d.1) y z.pads).map fun p => (sh (some p.1), (o.2, T), p.2)) F := by
    rw [State.stepped]
    rcases e : trip x o.1 o.2.1 with _ | y
    · simp only [Option.elim_none, Option.map_none, upon_pure, avg_pure, h0]
    · simp only [Option.elim_some, Option.map_some, upon_map, upon_sample, avg_map, eager, h1 y _ e]; rfl
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · cases x with
    | unpad c => simp only [answer, base, upon_pure, keyOf, Option.map_none, Option.elim_none, avg_pure]; rfl
    | net r j y =>
      simp only [answer, base, upon_bind, upon_map]
      exact congrArg _ (funext₂ fun o T => step _ o T F _ (by cases trip _ _ _ <;> rfl) fun _ _ e => by rw [e]; rfl)
    | turn c y =>
      simp only [answer, base, upon_bind, upon_map]
      exact congrArg _ (funext₂ fun o T => step _ o T F _ (by cases trip _ _ _ <;> rfl) fun _ _ e => by rw [e]; rfl)
    | _ => simp only [answer, base, upon_map, keyOf, Option.map_none, Option.elim_none, avg_pure]; rfl
  · simp only [answer, base, upon_map, keyOf, Option.map_none, Option.elim_none, avg_pure]; rfl
  · simp only [answer, base, upon_bind, State.final]
    refine congrArg _ (funext₂ fun o T => ?_)
    rcases o.1 with _ | f
    · simp only [Option.elim_none, upon_pure, keyOf, Option.map_none, avg_pure]; rfl
    · simp only [Option.elim_some, upon_map, upon_sample, keyOf, Option.map_none, Option.elim_none, avg_pure]; rfl
end MoulinUnaided.Whole.PadLayer
