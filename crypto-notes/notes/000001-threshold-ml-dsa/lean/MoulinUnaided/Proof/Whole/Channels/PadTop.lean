import Common.Hops.Proof.LawVal
import MoulinUnaided.Proof.Whole.Channels.PadHop
open Common.Hop Moulin.Engine MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.PadLayer
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open scoped ENNReal
open Moulin.Engine (Task Tossed)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_bind' avg_map val_ret val_draw val_ask)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α β : Type} {s s' : Box.State G} {b : Request G} {c : ℕ} {u : Box.Run G} {x : Call G} {m : Msg} {y : Option Msg}

theorem val_eq_rel {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → Prop) (last : ∀ a s t, Rel s t → fin a s = fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s' t', Rel s' t' → F (r, s') = F' (r, t')) → avg (h x s) F = avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → Hop.val h fin p s = Hop.val h' fin' p t := by
  induction p with
  | ret a => intro s t e; rw [Shared.Gauss.Tool.Hyb.val_ret, Shared.Gauss.Tool.Hyb.val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [Shared.Gauss.Tool.Hyb.val_draw, Shared.Gauss.Tool.Hyb.val_draw]; exact congrArg _ (funext fun b => ih b s t e)
  | ask x k ih => intro s t e; rw [Shared.Gauss.Tool.Hyb.val_ask, Shared.Gauss.Tool.Hyb.val_ask]; exact step x s t _ _ e fun r s' t' e' => ih r s' t' e'
abbrev Sums (G : Box.Setup) := Key G → Finset (Box.Party G) × Long
def joint (x : Join.Ask G) (z : Kept G × W G) : X (Reply x × Kept G × W G) := (fun r => (r.1.1, r.1.2, r.2)) <$> low (host x z.1) z.2
structure Rel (s : Box.State G) (k : Sums G) (κ : Kept G) : Prop where
  good : Good s
  seats : κ.1 = s.runs.map Run.parties
  sums : ∀ d, (k d).1 = senders s d ∧ κ.2 d = (senders s d, (k d).2 + hidden s d)
theorem Rel.put {k κ} (I : Rel s k κ) (h : Put s s') : Rel s' k κ ∧ Done s' = Done s := by
  have e : senders s' = senders s := (h.fine I.good).2
  exact ⟨⟨I.good.put h, h.runs ▸ I.seats, fun d => by rw [e, hidden, h.runs, h.waves]; exact I.sums d⟩, by unfold Done; rw [e]⟩
theorem upon_low (b : β) (w : W G) (T F) : upon (low (pure b) w) T F = F (b, w) T := avg_pure _ _
theorem low_sample (p : PMF β) (w : W G) : low (sample p) w = (·, w) <$> sample p := rfl
theorem cover_eq {k κ} (I : Rel s k κ) {o : Option Msg} (h : Went x s (o, s')) (cs : Tossed (eng G)) (T : Tb)
    (F : (Option Msg × Option Long) → Sums G → ℝ≥0∞) (F' : (Option Msg × Option Long) × Kept G → W G → Tb → ℝ≥0∞)
    (hF : ∀ r k' κ', Rel s' k' κ' → F r k' = F' (r, κ') (veiled (Done s') s', cs) T) :
    (trip x o s').elim (F (o, none) k) (fun y => avg (oneByOne (fun d => d.1) (y.1, y.2.1) k) fun p =>
      F (some .quiet, some (y.2.2 + p.1)) p.2) = upon (low (cover x o κ) (veiled (Done s) s', cs)) T fun r => F' r.1 r.2 := by
  rw [cover, show low (pass (.up ⟨.look, trivial⟩) >>= _) _ = _ from low_then (.up ⟨.look, trivial⟩) _ _, Join.answer, Box.answer,
    map_pure, pure_bind, look_veil]
  rcases h with ⟨h, h'⟩ | ⟨m, c, b, y, rfl, V⟩
  · dsimp only at h h' ⊢
    rw [trip_put h', show (o.bind fun y => (moved x s'.look.2.1).map (y, ·)) = none by
      rcases h' with rfl | h'; exacts [rfl, by simp [h']], ← (I.put h).2]
    exact (hF _ _ _ (I.put h).1).trans (upon_pure T ((_, _), _) fun r => F' r.1 r.2).symm
  obtain ⟨u, hu, hj, ht⟩ := V.run
  have hm : moved x (s'.requests.map fun a => (a.party, a.run, a.seen)) = some (b.party, b.run, b.seen) := V.moved _
  have sent := (Went.fine (.inr ⟨m, c, b, y, rfl, V⟩) I.good).2
  dsimp only at ht sent V ⊢
  rw [ht] at sent ⊢
  have tag : (b.party, b.run, b.seen, none) ∈ s'.tags ↔ b.seen ∈ keys b := by
    have S := V.shape
    have nc : ¬ Calm b.seen := S.not_calm (by cases S.form <;> rename_i h1 _ _ _ <;> rw [h1] <;> simp [List.suffix_cons_iff])
    refine (V.good.tags _ _ _ _ nc).trans ⟨fun ⟨_, a, ha, e₁, e₂, h⟩ => ?_,
      fun h => ⟨rfl, b, List.mem_of_getElem? V.here, rfl, rfl, h⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    cases V.alone hi e₁ e₂ (key_step h); cases hi.symm.trans V.here; exact h
  simp only [Option.bind_some, hm, Option.map_some, State.look]
  rcases y with _ | y
  · obtain ⟨rfl, -⟩ : m = .quiet ∧ _ := V.outs.resolve_left fun ⟨_, _, e, _⟩ => nomatch e
    have nk : b.seen ∉ keys b := fun h => V.fresh (by have := V.steps; rw [Option.map_none, Option.toList_none, List.append_nil] at this
                                                      exact this ▸ key_step h)
    have e : senders s' = senders s := sent
    rw [if_neg (c := covers .quiet = true) Bool.false_ne_true]
    erw [if_neg (tag.not.2 nk)]
    rw [show Done s = Done s' by unfold Done; rw [e]]
    refine (hF _ _ _ ⟨V.good, V.runs ▸ I.seats, fun d => ?_⟩).trans (upon_pure T ((_, _), _) fun r => F' r.1 r.2).symm
    rw [e, V.hidden hu]; simpa using I.sums d
  obtain ⟨-, h2, h3⟩ := sent
  obtain ⟨k1, k2⟩ := I.sums (u.parties, b.run, b.seen)
  have hP : κ.1.getD b.run ∅ = u.parties := by rw [I.seats, List.getD_eq_getElem?_getD, List.getElem?_map, hu]; rfl
  have next (p q : Long) (e : q = vec (field b.seen y) + p) : Rel s' (update k (u.parties, b.run, b.seen) (insert b.party (k (u.parties, b.run, b.seen)).1,
      (k (u.parties, b.run, b.seen)).2 + p)) (κ.1, update κ.2 (u.parties, b.run, b.seen) (insert b.party (κ.2 (u.parties, b.run, b.seen)).1,
      (κ.2 (u.parties, b.run, b.seen)).2 + (q - vec (field b.seen m)))) := by
    refine ⟨V.good, V.runs ▸ I.seats, fun d => ?_⟩
    rw [h3, V.hidden hu]
    by_cases hd : d = (u.parties, b.run, b.seen)
    · subst hd
      simp only [update_self, k1, k2, if_true, Option.elim_some, e, true_and, Prod.mk.injEq]; abel
    · simp only [update_of_ne hd, if_neg hd, add_zero]; exact I.sums d
  have other (r L) (h : ¬ (r = b.run ∧ L = b.seen)) : Done s' r L ↔ Done s r L := by
    have (P : Finset (Box.Party G)) : senders s' (P, r, L) = senders s (P, r, L) := by
      rw [h3, update_of_ne fun e => h (by cases e; exact ⟨rfl, rfl⟩)]
    simp only [Done, this]
  have same (h : ∀ a ∈ s'.requests, a.run = b.run → b.seen ∈ keys a → (Done s' b.run b.seen ↔ Done s b.run b.seen)) :
      veiled (Done s) s' = veiled (Done s') s' := congrArg (fun ws => ({ s' with requests := ws } : Box.State G))
    (List.map_congr_left fun a ha => hide_congr fun L hL => by
      by_cases e : a.run = b.run ∧ L = b.seen
      exacts [e.1 ▸ e.2 ▸ (h a ha e.1 (e.2 ▸ hL)).symm, (other _ _ e).symm])
  have masked (l) (hl : u.parties \ G.C ⊆ insert b.party (senders s (u.parties, b.run, b.seen)) → ∃ v,
      low (unpads b.seen l) (veiled (Done s) s', cs) = pure (v, veiled (Done s') s', cs) ∧
      vec (field b.seen m) + v - hidden s (u.parties, b.run, b.seen) = vec (field b.seen y)) :
      avg (oneByOne (fun d => d.1) ((u.parties, b.run, b.seen), b.party) k) (fun p => F (some .quiet, some (vec (field b.seen y) + p.1)) p.2) =
      upon (low (mask m b.party b.run b.seen l κ) (veiled (Done s) s', cs)) T fun r => F' r.1 r.2 := by
    simp only [mask, hP, oneByOne, Shared.Gauss.Tool.Hyb.avg_map, k1, k2, low_map, upon_map] at next ⊢
    split_ifs with hd
    · obtain ⟨v, e, e'⟩ := hl hd
      rw [avg_pure, low_map, e, map_pure, upon_pure]
      dsimp only
      rw [show vec (field b.seen m) + v - ((k (u.parties, b.run, b.seen)).2 + hidden s (u.parties, b.run, b.seen)) =
        vec (field b.seen y) + -(k (u.parties, b.run, b.seen)).2 by rw [← e']; abel]
      exact hF _ _ _ (next _ _ rfl)
    · rw [low_sample, upon_map, upon_sample, same fun _ _ _ _ =>
        iff_of_false (fun h => hd (by have := h.sent (V.runs ▸ hu); rwa [h3, update_self] at this)) fun h => h2 (h.sent hu hj)]
      exact (congrArg _ (funext fun p => hF _ _ _ (next p _ rfl))).trans (avg_equiv (Equiv.addLeft (vec (field b.seen y))) fun q =>
        F' ((some .quiet, some q), κ.1, update κ.2 _ (_, _ + (q - _))) _ T)
  rcases V.outs with ⟨v, rfl, e, -⟩ | ⟨rfl, h⟩
  · cases e
    obtain ⟨z, l, e⟩ := V.five rfl rfl
    have h0 : hidden s (u.parties, b.run, b.seen) = 0 := ite_eq_right_iff.2 fun _ => sum_eq_zero fun i _ => by
      rcases hi : s.requests[i]? with _ | a
      exacts [rfl, ite_eq_right_iff.2 fun _ => out_zero (e ▸ four_not_key (I.good.shape a (List.mem_of_getElem? hi)))]
    rw [if_pos (c := covers _ = true) rfl]
    exact masked [] fun _ => ⟨0, by rw [same fun a ha _ h => absurd (e ▸ h) (four_not_key (V.good.shape a ha))]; rfl,
      by rw [h0, add_zero, sub_zero]⟩
  · rw [if_neg (c := covers .quiet = true) Bool.false_ne_true]
    erw [if_pos (tag.2 (by simp [keys, h]))]
    refine masked _ fun hd => ⟨_, V.shown I.good hu hj hd cs, ?_⟩
    rw [V.hidden hu, if_pos rfl, Option.elim_some]; abel
def Tied (z : (W G × Tb) × Sums G) (t : (Kept G × W G) × Tb) : Prop :=
  Rel z.1.1.1 z.2 t.1.1 ∧ t.1.2 = (veiled (Done z.1.1.1) z.1.1.1, z.1.1.2) ∧ t.2 = z.1.2
theorem step_eq (x : Join.Ask G) (z t F F') (h : Tied z t) (hF : ∀ r z' t', Tied z' t' → F (r, z') = F' (r, t')) :
    avg (via (kern' base) keyOf shows (oneByOne fun d => d.1) x z) F = avg (kern' joint x t) F' := by
  obtain ⟨⟨⟨s, cs⟩, T⟩, k⟩ := z
  obtain ⟨⟨κ, w'⟩, T'⟩ := t
  obtain ⟨I, rfl, rfl⟩ : Rel s k κ ∧ w' = (veiled (Done s) s, cs) ∧ T = T' := ⟨h.1, h.2.1, h.2.2.symm⟩
  rw [via, avg_bind', avg_kern', avg_kern', joint, upon_map]
  have put {r s' T} (h : Put s s') : F (r, ((s', cs), T), k) = F' (r, (κ, veiled (Done s) s', cs), T) :=
    hF _ _ _ ⟨(I.put h).1, by rw [(I.put h).2], rfl⟩
  have wave (x : Call G) (o : Option Msg × Box.State G) (T) (h : Went x s o) (F : (Option Msg × Option Long) × _ → ℝ≥0∞)
      (F' : (Option Msg × Option Long) × (Kept G × W G) × Tb → ℝ≥0∞) (hF : ∀ r z' t', Tied z' t' → F (r, z') = F' (r, t'))
      (sh : Option Long → Option Msg × Option Long) (h0 : sh none = (o.1, none))
      (h1 : ∀ y p, trip x o.1 o.2 = some y → sh (some p) = (some .quiet, some (y.2.2 + p))) :
      avg (((trip x o.1 o.2).map fun y => (y.1, y.2.1)).elim (.pure (sh none, ((o.2, cs), T), k)) fun y =>
        (oneByOne (fun d => d.1) y k).map fun p => (sh (some p.1), ((o.2, cs), T), p.2)) F =
      upon (low (cover x o.1 κ) (veiled (Done s) o.2, cs)) T fun r T => F' (r.1.1, (r.1.2, r.2), T) := by
    have := cover_eq I h cs T (fun r k => F (r, ((o.2, cs), T), k)) (fun r w T => F' (r.1, (r.2, w), T))
      fun r k' κ' h => hF _ _ _ ⟨h, rfl, rfl⟩
    refine Eq.trans ?_ this
    rcases e : trip x o.1 o.2 with _ | y
    exacts [by rw [Option.map_none, Option.elim_none, avg_pure, h0]; rfl, by simp only [Option.map_some, Option.elim_some, Shared.Gauss.Tool.Hyb.avg_map, h1 y _ e]]
  dsimp only
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · cases x with
    | unpad c => exact (upon_pure ..).trans ((avg_pure ..).trans ((put .refl).trans (by erw [upon_low]; rfl)))
    | net r j y =>
      rw [host, low_then, veil_up I.good _ (fun _ h => by cases h), bind_map_left, upon_bind, base, Join.answer, upon_map, upon_map,
        upon_map]
      exact upon_congr T (went_net I.good r j y) fun o T h => wave _ o T h F F' hF _ (by cases trip _ _ _ <;> rfl) fun _ _ e => by rw [e]; rfl
    | turn c y =>
      rw [host, low_then, veil_up I.good _ (fun _ h => by cases h), bind_map_left, upon_bind, base, Join.answer, upon_map, upon_map,
        upon_map]
      exact upon_congr T (went_wave I.good c y) fun o T h => wave _ o T h F F' hF _ (by cases trip _ _ _ <;> rfl) fun _ _ e => by rw [e]; rfl
    | relay r j L =>
      simp only [host, base, low_map, upon_map]
      erw [low_pass, veil_up I.good ⟨.relay r j L, h⟩ fun _ h => by cases h]
      simp only [upon_map, Join.answer]
      exact upon_congr T (put_relay I.good r j L) fun o T h => (avg_pure ..).trans (put h)
    | ora y =>
      simp only [host, base, low_map, upon_map]
      erw [low_pass]
      simp only [Join.answer, Box.answer, upon_map]
      exact congrArg _ (funext₂ fun _ _ => (avg_pure ..).trans (put .refl))
    | look =>
      simp only [host, base, low_map, upon_map]
      erw [low_pass]
      simp only [Join.answer, Box.answer, upon_map, look_veil, upon_pure]
      exact (avg_pure ..).trans (put .refl)
    | _ => exact h.elim
  · simp only [host, base, low_map, upon_map]
    erw [low_pass]
    simp only [Join.answer]
    split_ifs
    · simp only [upon_map, upon_sample]
      exact congrArg _ (funext fun _ => (avg_pure ..).trans (hF _ _ _ ⟨I, rfl, rfl⟩))
    · simp only [upon_pure]; exact (avg_pure ..).trans (put .refl)
  · rw [host, low_then, veil_gate, bind_map_left, upon_bind, base, upon_bind]
    refine upon_congr T (gate_went rid a u out (s, cs)) fun o T ⟨h0, h⟩ => ?_
    rcases h with rfl | ⟨h, h'⟩
    · exact (upon_pure ..).trans ((avg_pure ..).trans ((put .refl).trans (by erw [upon_low]; rfl)))
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨g, e'⟩ := h'.good I.good
    obtain ⟨u', st, h1, h2, h3, -⟩ := h'
    simp only [e, Option.elim_some, low_map, low_sample, upon_map, upon_sample]
    refine congrArg _ (funext fun π => (avg_pure ..).trans (hF _ _ _ ⟨⟨g, by simp [h1, h2, I.seats], fun d => ?_⟩, ?_, rfl⟩))
    · rw [e', show hidden o.2.1 d = hidden s d from ?_]
      · exact I.sums d
      unfold hidden
      rw [h1, h3]
      rcases lt_or_ge d.2.1 s.runs.length with l | l
      · rw [List.getElem?_append_left l]
      · refine (ite_eq_right_iff.2 fun _ => sum_eq_zero fun i _ => ?_).trans (if_neg (by rw [List.getElem?_eq_none l]; simp)).symm
        rcases hi : s.requests[i]? with _ | a
        exacts [rfl, if_neg fun e : a.run = d.2.1 => (I.good.run_lt (List.mem_of_getElem? hi)).not_ge (e ▸ l)]
    · rw [show Done o.2.1 = Done s by unfold Done; rw [e']]
theorem serve_joint (B : Prog (Join.Ask G) Reply α) (κ : Kept G) (w : W G) :
    low (B.serve host κ) w = (fun r => ((r.1, r.2.1), r.2.2)) <$> B.serve joint (κ, w) := by
  induction B generalizing κ w with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b κ w)
  | ask x k ih =>
    refine (low_bind (host x κ) _ w).trans (Eq.trans ?_ (_root_.map_bind _ (joint x (κ, w)) _).symm)
    rw [joint, bind_map_left]
    exact bind_congr fun r => ih _ _ _
theorem low_aside (ν) (p : Below G β) (w : W G) (T) : (Prod.fst <$> p.serve (keeps ν) T).serve Join.answer w = low p w := by
  induction p generalizing w with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b w)
  | ask x k ih =>
    rcases x with x | e
    exacts [congrArg (Prog.bind _) (funext fun r => ih r.1 r.2), e.elim]
theorem padded_eq : Padded := fun G α last B hl => by
  let fin (a : α) (z : W G × Tb) : ℝ≥0∞ := lazy Ora.law (last a z.1.1) z.2 true
  have e₁ : lazy Ora.law ((B ()).serve answer ⟨(.init, []), fun _ => none, 0⟩ >>= fun r => last r.1 r.2.w.1) (fun _ => none) true =
      Hop.val (via (kern' base) keyOf shows (eager fun d => d.1)) (fun a z => fin a z.1) (B ()) (((.init, []), fun _ => none), fun _ => none) :=
    (lazy_run Ora.law answer (fun b z => last b z.w.1) ..).trans (val_eq_rel (fun z t => t = ((z.1.w, z.2), z.1.pads))
      (fun _ _ _ e => by subst e; rfl) (fun x z t F F' e h => by
        subst e; rw [← answer_eq]; exact congrArg _ (funext fun r => h _ _ _ rfl)) _ _ _ rfl)
  have e₂ := eager_eq (kern' base) keyOf shows (fun d : Key G => d.1) once fin (B ()) ((.init, []), fun _ => none) good_init
    (funext fun d => by simp [senders, State.init])
  have e₃ := val_eq_rel (fin := fun a z => fin a z.1) (fin' := fun a (t : (Kept G × W G) × Tb) => fin a (t.1.2, t.2)) Tied
    (fun a z t h => by
      simp only [fin, h.2.1, h.2.2]
      rw [← hl, ← hl a (veiled _ _), List.map_map]; rfl) step_eq (B ()) (((.init, []), fun _ => none), fun _ => (∅, 0))
    ((([], fun _ => (∅, 0)), .init, []), fun _ => none)
    ⟨⟨good_init, rfl, fun d => by simp [senders, hidden, State.init]⟩, rfl, rfl⟩
  have e₄ := lazy_run Ora.law joint (fun b z => last b z.2.1) (B ()) (([], fun _ => (∅, 0)), .init, []) fun _ => none
  refine congrArg ENNReal.toReal ((congrArg (fun p : PMF Bool => p true) (Bridge.law_on ..)).trans
    ((e₁.trans (e₂.trans (e₃.trans e₄.symm))).trans (Eq.symm ?_)))
  refine (congrArg (fun p : PMF Bool => p true) (Bridge.law_on ..)).trans (congrArg (lazy _ · _ true) ?_)
  refine (congrArg (· >>= fun r : α × W G => last r.1 r.2.1) (low_aside (fun z => z.elim)
    (Prod.fst <$> (B ()).serve host ([], fun _ => (∅, 0))) (.init, []) fun _ => none)).trans ?_
  rw [low_map, serve_joint, Functor.map_map, bind_map_left]
end MoulinUnaided.Whole.PadLayer
