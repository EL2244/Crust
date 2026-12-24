import Refine.Freshet.Statement.Prepare.Linked
import Refine.Freshet.Proof.Links.Watch
import Common.OracleGames.Proof.WholeTop
/-! # The game on hidden keys under a random table -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Common Rust Spec Prepare Classical Function
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono leaves_serve_inv)
open scoped ENNReal
open Refine.Nilas (label)
namespace Tables
abbrev Z := Bytes × Bytes
abbrev Lazy (X : Type) := X → Option Key
abbrev Reading := Prog Z fun _ => Key
variable {α β σ τ X : Type} {V : X → Type}

/-! ## Values at the end of a run -/
section Worth
variable {h : (x : X) → σ → Play (V x × σ)} {φ : σ → ℝ≥0∞}
def worth (p : Prog X V α) (h : (x : X) → σ → Play (V x × σ)) (s : σ) (φ : σ → ℝ≥0∞) : ℝ≥0∞ := mean (Common.fixed (fun _ => ()) (p.serve h s)) fun r => φ r.2
abbrev Step (S : α → β → Prop) (p : Play α) (q : Play β) : Prop := Coupled S 1 0 (Common.fixed (fun _ => ()) p) (Common.fixed (fun _ => ()) q)
theorem fbind (p : Play α) (f : α → Play β) : Common.fixed (fun _ => ()) (p >>= f) = (Common.fixed (fun _ => ()) p).bind fun a => Common.fixed (fun _ => ()) (f a) :=
  Common.fixed_bind' ..
theorem fsample (l : PMF α) : Common.fixed (fun _ => ()) (sample l : Play α) = l := PMF.bind_pure _
theorem fmap (f : α → β) (p : Play α) : Common.fixed (fun _ => ()) (f <$> p) = (Common.fixed (fun _ => ()) p).map f := fbind ..
theorem fleaves {P : α → Prop} {p : Play α} (h : Leaves P p) : ∀ r ∈ (Common.fixed (fun _ => ()) p).support, P r := by
  induction p with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hb
  | ask x => exact x.elim
theorem worth_call (x : X) (f : V x → Prog X V α) (s) : worth (call x >>= f) h s φ = mean (Common.fixed (fun _ => ()) (h x s)) fun r => worth (f r.1) h r.2 φ := by
  simp only [worth, serve_seq, serve_call, fbind, mean_bind]
theorem worth_sample (l : PMF β) (f : β → Prog X V α) (s) : worth (sample l >>= f) h s φ = mean l fun b => worth (f b) h s φ := by
  simp only [worth, serve_seq, serve_sample, fbind, fmap, fsample, mean_bind, mean_map]
variable (one : ∀ s, φ s ≤ 1)
include one
theorem worth_run {h' : (x : X) → τ → Play (V x × τ)} {I : σ → τ → Prop} {Won : τ → Prop} {φ' : τ → ℝ≥0∞} (won : ∀ x t, Won t → Leaves (Won ·.2) (h' x t))
    (wins : ∀ t, Won t → 1 ≤ φ' t) (step : ∀ x s t, I s t → Step (fun r r' => Won r'.2 ∨ r.1 = r'.1 ∧ I r.2 r'.2) (h x s) (h' x t)) (last : ∀ s t, I s t → φ s ≤ φ' t)
    (p : Prog X V α) {s t} (c : I s t) : worth p h s φ ≤ worth p h' t φ' := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact (mean_pure ..).le.trans ((last s t c).trans (Eq.ge (mean_pure ..)))
  | hs β l f ih => rw [worth_sample, worth_sample]; exact mean_mono _ fun b _ => ih b c
  | hc x f ih =>
    rw [worth_call, worth_call]
    simpa using step x s t c (fun r => worth (f r.1) h r.2 φ) (fun r => worth (f r.1) h' r.2 φ') (fun _ => mean_le_one _ fun _ => one _) fun r r' d => d.elim (fun d => (mean_le_one _ fun _ => one _).trans
      (le_mean _ fun u hu => wins _ (fleaves (leaves_serve_inv won _ d) u hu))) fun d => by rw [← d.1]; exact ih _ d.2
theorem worth_early {μ : PMF β} {h' : (x : X) → τ → Play (V x × τ)} {Pre : σ → τ → Prop} {Post : β → σ → τ → Prop} {Won : β → τ → Prop} {φ' : β → τ → ℝ≥0∞}
    (won : ∀ y x t, Won y t → Leaves (Won y ·.2) (h' x t)) (wins : ∀ y t, Won y t → 1 ≤ φ' y t)
    (post : ∀ y x s t, Post y s t → Step (fun r r' => Won y r'.2 ∨ r.1 = r'.1 ∧ Post y r.2 r'.2) (h x s) (h' x t)) (last : ∀ y s t, Post y s t → φ s ≤ φ' y t)
    (pre : ∀ x s t, Pre s t → Step (fun r r' => r.1 = r'.1 ∧ Pre r.2 r'.2) (h x s) (h' x t) ∨
      Step (fun r (w : β × V x × τ) => Won w.1 w.2.2 ∨ r.1 = w.2.1 ∧ Post w.1 r.2 w.2.2) (h x s) (sample μ >>= fun y => (y, ·) <$> h' x t))
    (first : ∀ s t, Pre s t → ∀ y, φ s ≤ φ' y t) (p : Prog X V α) {s t} (c : Pre s t) : worth p h s φ ≤ mean μ fun y => worth p h' t (φ' y) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact (mean_pure ..).le.trans (le_mean _ fun y _ => (first s t c y).trans (Eq.ge (mean_pure ..)))
  | hs β l f ih => simp only [worth_sample]; rw [mean_comm]; exact mean_mono _ fun b _ => ih b c
  | hc x f ih =>
    simp only [worth_call]
    rcases pre x s t c with d | d
    · rw [mean_comm]
      simpa using d (fun r => worth (f r.1) h r.2 φ) (fun r => mean μ fun y => worth (f r.1) h' r.2 (φ' y)) (fun _ => mean_le_one _ fun _ => one _) fun r r' d => by rw [← d.1]; exact ih _ d.2
    · simpa only [one_mul, add_zero, fbind, fmap, fsample, mean_bind, mean_map] using d (fun r => worth (f r.1) h r.2 φ) (fun w => worth (f w.2.1) h' w.2.2 (φ' w.1)) (fun _ => mean_le_one _ fun _ => one _)
        fun r w d => d.elim (fun d => (mean_le_one _ fun _ => one _).trans (le_mean _ fun u hu => wins _ _ (fleaves (leaves_serve_inv (won _) _ d) u hu))) fun d => by
          rw [← d.1]; exact worth_run one (won _) (wins _) (post _) (last _) _ d.2
end Worth

/-! ## The host that answers no to each new string -/
def lab (b : Bool) : Bytes := label (if b then "freshet/stamp" else "freshet/echo")
def spot (P : Bytes) (a : Key) (e : Bool × Bytes) : Z := (lab e.1, P ++ .ofFn a ++ e.2)
structure Mute where (names : Option (Bytes × Key × Key)) (tagged : List (Bool × Bytes)) (tried : List Bytes) (probes : List ((Bool × Bytes) × Bytes))
def mute (K : Key) : (x : Z ⊕ Tag) → Mute → Reading (Two (fun _ => Key) Tag.Reply x × Mute)
  | .inl z, s => (·, s) <$> call z
  | .inr (.name sid i l), s => if s.names.isSome then pure ((), s) else call (label "freshet/link", pair sid i l ++ .ofFn K) >>= fun a =>
      (fun b => ((), { s with names := some (pair sid i l, a, b) })) <$> call (label "freshet/sieve", pair sid i l ++ .ofFn K)
  | .inr (.tag b d), s => s.names.elim (pure ([], s)) fun n => (fun v => (.ofFn v, { s with tagged := (b, d) :: s.tagged })) <$> call (spot n.1 n.2.1 (b, d))
  | .inr (.test b d x), s => s.names.elim (pure (False, s)) fun n => if (b, d) ∈ s.tagged then (fun v => (x = .ofFn v, s)) <$> call (spot n.1 n.2.1 (b, d))
      else pure (False, { s with probes := ((b, d), x) :: s.probes })
  | .inr (.guess x), s => pure ((), { s with tried := x :: s.tried })
def Named (K : Key) (n : Bytes × Key × Key) (tried : List Bytes) : Prop := ∃ x ∈ tried, x ∈ [n.1 ++ .ofFn K, n.1 ++ .ofFn n.2.1, n.1 ++ .ofFn n.2.2]
/-- Some listed string is the value at its point. -/
def probe : List (Z × Bytes) → Reading Prop
  | [] => pure False
  | e :: L => call e.1 >>= fun v => (e.2 = .ofFn v ∨ ·) <$> probe L
def close (K : Key) (s : Mute) : Reading Prop := s.names.elim (pure False) fun n => (Named K n s.tried ∨ ·) <$> probe (s.probes.map fun e => (spot n.1 n.2.1 e.1, e.2))
def under (T : Z → Key) (p : Reading α) : Play α := p.via fun z => pure (T z)
theorem fixed_under (T : Z → Key) (p : Reading α) : Common.fixed T p = Common.fixed (fun _ => ()) (under T p) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact ih _
theorem probe_under (T : Z → Key) (L) : under T (probe L) = pure (∃ e ∈ L, e.2 = .ofFn (T e.1)) := by
  induction L with
  | nil => simp only [List.not_mem_nil, false_and, exists_false]; rfl
  | cons e L ih => rw [probe, under, via_bind, via_call, pure_bind, Common.via_map, ← under, ih, List.exists_mem_cons_iff]; rfl
theorem table_g (O : Oracles) (T : Z → Key) (s x) : bytesG (onTable O T) s x 32 = .ofFn (T (label s, x)) :=
  congrArg List.ofFn (funext fun i => Refine.RangeKeys.Bridge.ofFn_get _ i)
theorem muted (O : Oracles) (T : Z → Key) (D : Tagger Z fun _ => Key) (K : Key) :
    Common.fixed T (D.wins (onTable O T) K) True ≤ Common.fixed T (D.serve (mute K) ⟨none, [], [], []⟩ >>= fun r => close K r.2) True := by
  let Won (s : Mute) := ∃ n ∈ s.names, Named K n s.tried ∨ ∃ e ∈ s.probes, e.2 = .ofFn (T (spot n.1 n.2.1 e.1))
  have cl (s) : under T (close K s) = pure (Won s) := by
    obtain ⟨_ | n, _, _, _⟩ := s
    · simp only [Won, Option.not_mem_none, false_and, exists_false]; rfl
    · simp only [close, Option.elim_some, under, Common.via_map]
      rw [← under, probe_under]; simp only [Won, Option.mem_def, Option.some.injEq, exists_eq_left', List.mem_map, exists_exists_and_eq_and, map_pure]
  have tg (sid i l b d) : tagOf (onTable O T) b (link (onTable O T) sid i l (.ofFn K)) d = .ofFn (T (spot (pair sid i l) (T (label "freshet/link", pair sid i l ++ .ofFn K)) (b, d))) := by
    cases b <;> simp only [tagOf, stamp, echoTag, link, table_g, spot, lab, Bool.false_eq_true, if_false, if_true]
  simp only [← mean_ind_true, fixed_under T, Tagger.wins, under, Common.via_map, via_bind, via_serve, fbind, fmap, mean_bind, mean_map]
  simp only [← under.eq_1, cl]
  refine (worth_run (φ := fun s : Tags => ind s.won) (fun _ => ind_le_one _) (φ' := fun s => ind (Won s)) (Won := Won) (I := fun s t => ¬ s.won ∧ t.tagged = s.tagged ∧ t.tried = s.tried ∧
    t.names = s.names.map fun n => let P := pair n.1 n.2.1 n.2.2; (P, T (label "freshet/link", P ++ .ofFn K), T (label "freshet/sieve", P ++ .ofFn K)))
    ?_ (fun _ c => (ind_pos c).ge) ?_ (fun _ _ c => (ind_neg c.1).le.trans zero_le) D ⟨id, rfl, rfl, rfl⟩).trans_eq (congrArg _ (funext fun r => (mean_pure ..).symm))
  · rintro (z | _ | _ | _ | _) ⟨_, tg, tr, pr⟩ ⟨n, ⟨⟩, c⟩ <;> try exact ⟨n, rfl, c⟩
    · simp only [mute, Option.elim_some]
      split
      · exact ⟨n, rfl, c⟩
      · exact ⟨n, rfl, c.imp_right fun ⟨e, a, b⟩ => ⟨e, List.mem_cons_of_mem _ a, b⟩⟩
    · exact ⟨n, rfl, c.imp_left fun ⟨e, a, b⟩ => ⟨e, List.mem_cons_of_mem _ a, b⟩⟩
  have hid (sid i l) : hidden (onTable O T) sid i l (.ofFn K) = [pair sid i l ++ .ofFn K, pair sid i l ++ .ofFn (T (label "freshet/link", pair sid i l ++ .ofFn K)),
      pair sid i l ++ .ofFn (T (label "freshet/sieve", pair sid i l ++ .ofFn K))] := by simp only [hidden, link, sieve, table_g]
  rintro (z | ⟨sid, i, l⟩ | ⟨b, d⟩ | ⟨b, d, x⟩ | x) ⟨nm, tgd, tr, w⟩ ⟨n', tg', tr', pr⟩ ⟨nw, e1, e2, e3⟩ <;> dsimp only at nw e1 e2 e3 <;> subst e1 e2 e3
  · exact Coupled.pure (.inr ⟨rfl, nw, rfl, rfl, rfl⟩)
  · cases nm with
    | some n => exact Coupled.pure (.inr ⟨rfl, nw, rfl, rfl, rfl⟩)
    | none => exact Coupled.pure (Classical.or_iff_not_imp_left.2 fun n => ⟨rfl, fun c => c.elim nw fun c => n ⟨_, rfl, .inl (by rw [hid] at c; exact c)⟩, rfl, rfl, rfl⟩)
  · cases nm with
    | none => exact Coupled.pure (.inr ⟨rfl, nw, rfl, rfl, rfl⟩)
    | some n => exact Coupled.pure (.inr ⟨tg .., nw, rfl, rfl, rfl⟩)
  · cases nm with
    | none => exact Coupled.pure (.inr ⟨by simp, fun c => c.elim nw (by simp), rfl, rfl, rfl⟩)
    | some n =>
      simp only [tags, mute, Option.map_some, Option.elim_some, Option.mem_def, Option.some.injEq, exists_eq_left', tg]
      split
      · rename_i c; exact Coupled.pure (.inr ⟨rfl, fun e => e.elim nw fun e => e.2 c, rfl, rfl, rfl⟩)
      · refine Coupled.pure (Classical.or_iff_not_imp_left.2 fun c => ?_)
        have no := fun e => c ⟨_, rfl, .inr ⟨_, List.mem_cons_self, e⟩⟩
        exact ⟨eq_false no, fun e => e.elim nw fun e => no e.1, rfl, rfl, rfl⟩
  · refine Coupled.pure (Classical.or_iff_not_imp_left.2 fun c => ⟨rfl, fun e => e.elim nw fun ⟨n, a, b⟩ => c ⟨_, congrArg (Option.map _) a, .inl ⟨x, List.mem_cons_self, hid .. ▸ b⟩⟩, rfl, rfl, rfl⟩)

/-! ## Tables that fill as they are read -/
def put (T : Lazy X) (z : X) (v : Key) : Lazy X := update T z (some v)
theorem put_self (T : Lazy X) (z v) : put T z v z = some v := update_self ..
theorem put_ne {T : Lazy X} {z z' v} (h : z' ≠ z) : put T z v z' = T z' := update_of_ne h ..
theorem put_same {T : Lazy X} {z v} (h : T z = some v) : put T z v = T := by rw [put, ← h, update_eq_self]
def look (z : X) (T : Lazy X) : Play (Key × Lazy X) := (T z).elim ((fun v => (v, put T z v)) <$> sample (unif Key)) fun v => pure (v, T)
theorem lazy_look (p : Reading α) (T : Lazy Z) : lazy (fun _ => unif Key) p T = (Common.fixed (fun _ => ()) (p.serve look T)).map Prod.fst := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_map Prod.fst (a, T)).symm
  | draw l k ih => simp only [lazy, ih]; exact (PMF.map_bind ..).symm
  | ask x k ih =>
    rw [lazy]
    show _ = PMF.map _ (Common.fixed _ (look x T >>= _))
    rw [fbind, look]
    cases T x <;> simp only [ih, Option.elim_none, Option.elim_some, fmap, fsample, PMF.map_bind, PMF.bind_map] <;> first | rfl | (erw [PMF.pure_bind])
/-- The chance that the string is the value at its point. -/
def odds (T : Lazy X) (e : X × Bytes) : ℝ≥0∞ := (T e.1).elim (1 / 2 ^ 256) fun v => ind (e.2 = .ofFn v)
theorem odds_look (z : X) (T : Lazy X) (L : List (X × Bytes)) : mean (Common.fixed (fun _ => ()) (look z T)) (fun r => (L.map (odds r.2)).sum) ≤ (L.map (odds T)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, mean_add]
    refine add_le_add ?_ ih
    unfold look
    cases h : T z with
    | some v => exact (mean_pure ..).le
    | none =>
      rw [Option.elim_none, fmap, fsample, mean_map]
      by_cases c : e.1 = z
      · simp only [odds, c, put_self, h, Option.elim_some, Option.elim_none]; exact Hid.bytes_mass (n := 32) _ []
      · simp only [odds, put_ne c, mean_const, le_refl]
theorem look_set (z : X) (T : Lazy X) : Leaves (fun r => r.2 z = some r.1) (look z T) := by
  unfold look
  cases h : T z; exacts [leaves_map _ fun _ => put_self .., h]
theorem probe_le (L : List (Z × Bytes)) (T : Lazy Z) : mean (Common.fixed (fun _ => ()) ((probe L).serve look T)) (fun r => ind r.1) ≤ (L.map (odds T)).sum := by
  induction L generalizing T with
  | nil => exact (mean_pure ..).le.trans (by simp)
  | cons e L ih =>
    simp only [probe, serve_seq, serve_call, serve_map, fbind, fmap, mean_bind, mean_map]
    refine le_trans (mean_mono _ fun r hr => ?_) (odds_look e.1 T (e :: L))
    rw [List.map_cons, List.sum_cons, odds, fleaves (look_set ..) r hr]
    exact (mean_ind_or_le ..).trans (add_le_add (mean_const ..).le (ih _))

/-! ## The host without secrets -/
structure Blind where
  (names : Option Bytes) (tagged : List (Bool × Bytes)) (tried : List Bytes) (probes : List ((Bool × Bytes) × Bytes)) (asked : List Z)
  (pub : Lazy Z) (own : Lazy (Bool × Bytes))
def blind : (x : Z ⊕ Tag) → Blind → Play (Two (fun _ => Key) Tag.Reply x × Blind)
  | .inl z, s => (fun r => (r.1, { s with asked := z :: s.asked, pub := r.2 })) <$> look z s.pub
  | .inr (.name sid i l), s => pure ((), if s.names.isSome then s else { s with names := some (pair sid i l) })
  | .inr (.tag b d), s => if s.names.isSome then (fun r => (.ofFn r.1, { s with tagged := (b, d) :: s.tagged, own := r.2 })) <$> look (b, d) s.own else pure ([], s)
  | .inr (.test b d x), s => if s.names.isSome then if (b, d) ∈ s.tagged then (fun r => (x = .ofFn r.1, { s with own := r.2 })) <$> look (b, d) s.own
      else pure (False, { s with probes := ((b, d), x) :: s.probes }) else pure (False, s)
  | .inr (.guess x), s => pure ((), { s with tried := x :: s.tried })
def Met (K : Key) (y : Key × Key) (s : Blind) : Prop := ∃ P ∈ s.names, Named K (P, y) s.tried ∨ ∃ z ∈ s.asked, z.2 = P ++ .ofFn K ∨ P ++ .ofFn y.1 <+: z.2
def filled (K : Key) (x : Z ⊕ Tag) (u : Mute × Lazy Z) : Play (Two (fun _ => Key) Tag.Reply x × Mute × Lazy Z) := (fun r => (r.1.1, r.1.2, r.2)) <$> (mute K x u.1).serve look u.2
def Alike (u : Mute × Lazy Z) (s : Blind) : Prop := s.tagged = u.1.tagged ∧ s.tried = u.1.tried ∧ s.probes = u.1.probes ∧ ∀ z, s.pub z ≠ none → z ∈ s.asked
def Post (K : Key) (y : Key × Key) (u : Mute × Lazy Z) (s : Blind) : Prop := Alike u s ∧ ∃ P, u.1.names = some (P, y) ∧ s.names = some P ∧ (∀ e, u.2 (spot P y.1 e) = s.own e) ∧
  ∀ z : Z, z.2 ≠ P ++ .ofFn K → ¬ P ++ .ofFn y.1 <+: z.2 → u.2 z = s.pub z
theorem spot_inj {P a e e'} (h : spot P a e = spot P a e') : e = e' := by
  obtain ⟨b, d⟩ := e; obtain ⟨b', d'⟩ := e'
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  cases List.append_cancel_left h2
  cases b <;> cases b' <;> first | rfl | exact absurd (show lab false = lab true from h1) (by decide) | exact absurd (show lab true = lab false from h1) (by decide)
theorem look_both {X' : Type} {z : X} {z' : X'} {T T'} (h : T z = T' z') : Step (fun r r' => r.1 = r'.1 ∧ r.2 = put T z r.1 ∧ r'.2 = put T' z' r.1)
    (look z T) (look z' T') := by
  unfold look
  rw [← h]
  cases e : T z with
  | none => simp only [Step, Option.elim_none, fmap]; exact ((Coupled.refl _).mono (fun _ _ c => c ▸ ⟨rfl, rfl, rfl⟩) le_rfl le_rfl).map
  | some v => exact Coupled.pure ⟨rfl, (put_same e).symm, (put_same (h.symm.trans e)).symm⟩
theorem met_stays (K y x) (s : Blind) (h : Met K y s) : Leaves (Met K y ·.2) (blind x s) := by
  obtain ⟨P, hP, c⟩ := h
  rcases x with z | _ | _ | _ | _ <;> simp only [blind, Option.isSome_of_mem hP, if_true]
  · exact leaves_map _ fun _ => ⟨P, hP, c.imp_right fun ⟨e, a, b⟩ => ⟨e, List.mem_cons_of_mem _ a, b⟩⟩
  · exact ⟨P, hP, c⟩
  · exact leaves_map _ fun _ => ⟨P, hP, c⟩
  · split; exacts [leaves_map _ fun _ => ⟨P, hP, c⟩, ⟨P, hP, c⟩]
  · exact ⟨P, hP, c.imp_left fun ⟨e, a, b⟩ => ⟨e, List.mem_cons_of_mem _ a, b⟩⟩
theorem known {T : Lazy Z} {L z v} (h : ∀ z, T z ≠ none → z ∈ L) (x : Z) (c : put T z v x ≠ none) : x ∈ z :: L := by
  by_cases e : x = z
  · exact e ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h x (by rwa [put_ne e] at c))
theorem post_step (K y x u s) (h : Post K y u s) : Step (fun r r' => Met K y r'.2 ∨ r.1 = r'.1 ∧ Post K y r.2 r'.2) (filled K x u) (blind x s) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, P, n1, n2, sp, off⟩ := h
  have own {e v} : (∀ e', put u.2 (spot P y.1 e) v (spot P y.1 e') = put s.own e v e') ∧
      ∀ z : Z, z.2 ≠ P ++ .ofFn K → ¬ P ++ .ofFn y.1 <+: z.2 → put u.2 (spot P y.1 e) v z = s.pub z :=
    ⟨fun e' => by
      by_cases c : e' = e
      · rw [c, put_self, put_self]
      · rw [put_ne c, put_ne fun d => c (spot_inj d), sp], fun z b c => by rw [put_ne fun d => c (by rw [d]; exact List.prefix_append ..), off z b c]⟩
  rcases x with z | _ | ⟨b, d⟩ | ⟨b, d, x⟩ | x <;>
    simp only [Step, filled, mute, blind, n1, n2, Option.isSome_some, if_true, Option.elim_some, serve_map, serve_call, serve_pure, map_pure, Functor.map_map, fmap, a1]
  · by_cases c : z.2 = P ++ .ofFn K ∨ P ++ .ofFn y.1 <+: z.2
    · exact Coupled.map (Coupled.of_forall _ fun _ _ _ => .inl ⟨P, rfl, .inr ⟨z, List.mem_cons_self, c⟩⟩)
    refine ((look_both (off z (not_or.1 c).1 (not_or.1 c).2)).mono (fun r r' ⟨e1, e2, e3⟩ => .inr ⟨e1, ⟨rfl, a2, a3, fun w => by rw [e3]; exact known a4 w⟩, P, n1, rfl, fun e => ?_, fun w b d => ?_⟩) le_rfl le_rfl).map
    · rw [e2, put_ne fun d => c (.inr (by rw [← d]; exact List.prefix_append ..)), sp]
    · rw [e2, e3]
      dsimp only
      by_cases f : w = z
      · rw [f, put_self, put_self]
      · rw [put_ne f, put_ne f, off w b d]
  · refine Coupled.pure (Or.inr ?_); exact ⟨by trivial, ⟨a1, a2, a3, a4⟩, P, n1, n2, sp, off⟩
  · exact ((look_both (sp (b, d))).mono (fun r r' ⟨e1, e2, e3⟩ => .inr ⟨by rw [e1], ⟨rfl, a2, a3, a4⟩, P, rfl, rfl, e2 ▸ e3 ▸ own.1, e2 ▸ own.2⟩) le_rfl le_rfl).map
  · split
    · simp only [serve_map, serve_call, fmap, PMF.map_comp]
      exact ((look_both (sp (b, d))).mono (fun r r' ⟨e1, e2, e3⟩ => .inr ⟨by rw [Function.comp, e1], ⟨rfl, a2, a3, a4⟩, P, n1, rfl, e2 ▸ e3 ▸ own.1, e2 ▸ own.2⟩) le_rfl le_rfl).map
    · rw [serve_pure, ← fmap, map_pure]
      refine Coupled.pure (Or.inr ?_); exact ⟨by trivial, ⟨rfl, a2, congrArg _ a3, a4⟩, P, rfl, rfl, sp, off⟩
  · refine Coupled.pure (Or.inr ?_); exact ⟨by trivial, ⟨rfl, congrArg _ a2, a3, a4⟩, P, rfl, rfl, sp, off⟩
theorem blinded (D : Tagger Z fun _ => Key) (K : Key) : lazy (fun _ => unif Key) (D.serve (mute K) ⟨none, [], [], []⟩ >>= fun r => close K r.2) (fun _ => none) True ≤
    mean (unif (Key × Key)) fun y => worth D blind ⟨none, [], [], [], [], fun _ => none, fun _ => none⟩ fun s => ind (Met K y s) + (s.probes.map (odds s.own)).sum := by
  rw [lazy_look, ← mean_ind_true, mean_map, serve_seq, serve_serve_pair, fbind, fmap, mean_bind, mean_map]
  refine worth_early (h := filled K) (φ := fun u => mean (Common.fixed (fun _ => ()) ((close K u.1).serve look u.2)) fun r => ind r.1) (fun _ => mean_ind_le_one ..)
    (Pre := fun u s => Alike u s ∧ u.1.names = none ∧ s.names = none ∧ u.2 = s.pub ∧ s.own = fun _ => none) (Post := Post K) (Won := Met K) (met_stays K)
    (fun _ _ c => (ind_pos c).ge.trans le_self_add) (post_step K) ?_ ?_ (fun u s c y => by rw [close, c.2.1]; exact (mean_pure ..).le.trans (by simp)) D
    ⟨⟨rfl, rfl, rfl, fun _ c => (c rfl).elim⟩, rfl, rfl, rfl, rfl⟩
  · rintro y u s ⟨⟨-, a2, a3, -⟩, P, n1, n2, sp, -⟩
    simp only [close, n1, Option.elim_some, serve_map, fmap, mean_map]
    refine (mean_ind_or_le ..).trans (add_le_add ((mean_const ..).le.trans (ind_mono fun c => ⟨P, n2, .inl (a2 ▸ c)⟩)) ((probe_le ..).trans_eq ?_))
    rw [List.map_map, a3]
    exact congrArg _ (List.map_congr_left fun e _ => by simp only [Function.comp, odds, sp])
  rintro x ⟨⟨n1, tg, tr, pr⟩, T'⟩ ⟨n2, t1, t2, t3, ak, T, ow⟩ ⟨⟨e1, e2, e3, a4⟩, e4, e5, e6, e7⟩
  dsimp only at e1 e2 e3 a4 e4 e5 e6 e7
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : tg = t1 ∧ tr = t2 ∧ pr = t3 ∧ none = n1 ∧ none = n2 ∧ T = T' ∧ (fun _ => none) = ow := ⟨e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm, e7.symm⟩
  rcases x with z | ⟨sid, i, l⟩ | _ | _ | _
  · refine .inl ?_
    simp only [Step, filled, mute, blind, serve_map, serve_call, Functor.map_map, fmap]
    exact ((look_both (T := T) (T' := T) rfl).mono (fun r r' ⟨e1, e2, e3⟩ => ⟨e1, ⟨rfl, rfl, rfl, fun w => by rw [e3]; exact known a4 w⟩, rfl, rfl, e2.trans e3.symm, rfl⟩) le_rfl le_rfl).map
  swap; · exact .inl (Coupled.pure ⟨rfl, ⟨rfl, rfl, rfl, a4⟩, rfl, rfl, rfl, rfl⟩)
  swap; · exact .inl (Coupled.pure ⟨rfl, ⟨rfl, rfl, rfl, a4⟩, rfl, rfl, rfl, rfl⟩)
  swap; · exact .inl (Coupled.pure ⟨rfl, ⟨rfl, rfl, rfl, a4⟩, rfl, rfl, rfl, rfl⟩)
  refine .inr ?_
  generalize hP : pair sid i l = P
  have right : Common.fixed (fun _ => ()) (sample (unif (Key × Key)) >>= fun y => (y, ·) <$> blind (.inr (.name sid i l)) ⟨none, tg, tr, pr, ak, T, fun _ => none⟩) =
      (unif (Key × Key)).map fun y => (y, (), ⟨some P, tg, tr, pr, ak, T, fun _ => none⟩) := by rw [fbind, fsample, ← hP]; rfl
  rw [Step, right]
  by_cases c : ∃ z ∈ ak, z.2 = P ++ .ofFn K
  · exact fun F F' h1 hF => by
      rw [one_mul, add_zero, mean_map]
      exact mean_le _ fun r _ => le_mean _ fun y _ => hF _ _ (.inl ⟨P, rfl, .inr (c.imp fun _ c => ⟨c.1, .inl c.2⟩)⟩)
  have un (s) : T (s, P ++ .ofFn K) = none := by by_contra d; exact c ⟨_, a4 _ d, rfl⟩
  have ne : (label "freshet/sieve", P ++ List.ofFn K) ≠ (label "freshet/link", P ++ .ofFn K) := fun d => absurd (Prod.mk.inj d).1 (by decide)
  intro F F' _ hF
  simp only [filled, mute, hP, Option.isSome_none, Bool.false_eq_true, if_false, serve_seq, serve_map, serve_call, look, un, Option.elim_none, fbind, fmap, fsample, mean_bind, mean_map,
    put_ne ne, one_mul, add_zero, mean_unif_prod]
  refine mean_mono _ fun a _ => mean_mono _ fun b _ => hF _ _ (Classical.or_iff_not_imp_left.2 fun n => ⟨rfl, ⟨rfl, rfl, rfl, a4⟩, P, rfl, rfl, fun e => ?_, fun z d _ => ?_⟩)
  · have (s : String) (h : ∀ b, lab b ≠ label s) : spot P a e ≠ (label s, P ++ .ofFn K) := fun d => h _ (Prod.mk.inj d).1
    dsimp only
    rw [put_ne (this _ (by decide)), put_ne (this _ (by decide))]
    by_contra d
    exact n ⟨P, rfl, .inr ⟨_, a4 _ d, .inr (List.prefix_append ..)⟩⟩
  · dsimp only
    rw [put_ne fun e => d (by rw [e]), put_ne fun e => d (by rw [e])]
theorem met_le (s : Blind) : (mean (unif Key) fun K => mean (unif (Key × Key)) fun y => ind (Met K y s)) ≤ (3 * s.tried.length + 2 * s.asked.length : ℕ) / 2 ^ 256 := by
  cases hP : s.names with
  | none => simp [Met, hP]
  | some P =>
    have one (x : Bytes) : mean (unif Key) (fun K => ind (x = P ++ .ofFn K)) ≤ 1 / 2 ^ 256 := Hid.bytes_mass (n := 32) x P
    rw [← mean_unif_prod fun w : Key × Key × Key => ind (Met w.1 w.2 s)]
    simp only [Met, hP, Option.mem_def, Option.some.injEq, exists_eq_left', Named]
    have a (x) : mean (unif (Key × Key × Key)) (fun w => ind (x = P ++ .ofFn w.1)) ≤ 1 / 2 ^ 256 := by simpa only [mean_unif_prod, mean_const] using one x
    have b (x) : mean (unif (Key × Key × Key)) (fun w => ind (x = P ++ .ofFn w.2.1)) ≤ 1 / 2 ^ 256 := by simpa only [mean_unif_prod, mean_const] using one x
    have c (x) : mean (unif (Key × Key × Key)) (fun w => ind (x = P ++ .ofFn w.2.2)) ≤ 1 / 2 ^ 256 := by simpa only [mean_unif_prod, mean_const] using one x
    refine (mean_ind_or_le ..).trans ((add_le_add (list_le _ _ _ (δ := 1 / 2 ^ 256 + (1 / 2 ^ 256 + 1 / 2 ^ 256)) fun x => ?_)
      (list_le _ _ _ (δ := 1 / 2 ^ 256 + 1 / 2 ^ 256) fun z => (mean_ind_or_le ..).trans (add_le_add (a _) ((mean_ind_mono _ fun w _ ⟨r, e⟩ => ?_).trans
        (b (z.2.take (P.length + 32))))))).trans_eq ?_)
    rotate_left 1
    swap
    rotate_right 1
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact (mean_ind_or_le ..).trans (add_le_add (a x) ((mean_ind_or_le ..).trans (add_le_add (b x) (c x))))
    · rw [← e, List.take_left' (by rw [List.length_append, List.length_ofFn])]
    · push_cast; simp only [div_eq_mul_inv]; ring
theorem count {o : Z ⊕ Tag → Bool} {Ψ : Blind → ℝ≥0∞} {δ} {I : Blind → Prop} (hi : ∀ x s, I s → Leaves (I ·.2) (blind x s))
    (h : ∀ x s, I s → mean (Common.fixed (fun _ => ()) (blind x s)) (fun r => Ψ r.2) ≤ Ψ s + (o x).toNat * δ) (D : Prog (Z ⊕ Tag) (Two (fun _ => Key) Tag.Reply) α) {n}
    (hD : D.Calls o n) {s} (hs : I s) : worth D blind s Ψ ≤ Ψ s + n * δ := by
  induction D using Prog.induction_do generalizing s n with
  | hp a => exact (mean_pure ..).le.trans le_self_add
  | hs β l f ih => rw [worth_sample]; exact mean_le _ fun b _ => ih b (hD b) hs
  | hc x f ih =>
    rw [worth_call]
    refine (mean_mono _ fun r hr => ih r.1 (n := n - (o x).toNat) (by exact hD.2 r.1) (fleaves (hi x s hs) r hr)).trans ?_
    rw [mean_add_const]
    refine (add_le_add (h x s hs) le_rfl).trans_eq ?_
    rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hD.1]
end Tables
open Tables in
theorem hiddenOnTables : HiddenOnTables := by
  intro O D q u t hq hu ht
  have one (p : PMF Prop) : ∑' a, p a * (if a then 1 else 0) = p True := by
    rw [tsum_eq_single True fun b hb => by simp [show ¬ b from fun h => hb (eq_true h)]]; simp
  let P : Reading Prop := sample (unif Key) >>= fun K => D.serve (mute K) ⟨none, [], [], []⟩ >>= fun r => close K r.2
  refine (MeasureTheory.lintegral_mono (g := fun T => Common.fixed T P True) fun T => ?_).trans ?_
  · simp only [keyed, Env.ofReal_pr, Env.law_fixed, ← mean_ind_true]
    exact (mean_bind ..).trans_le ((mean_mono _ fun K _ => (mean_ind_true _).trans_le ((muted O T D K).trans_eq (mean_ind_true _).symm)).trans_eq (mean_bind ..).symm)
  simp only [← one]
  refine (Common.drawn _ _ _ _ P _).symm.trans_le ?_
  rw [one, ← mean_ind_true]
  refine (mean_bind ..).trans_le ((mean_mono _ fun K _ => (mean_ind_true _).trans_le (blinded D K)).trans ?_)
  let s₀ : Blind := ⟨none, [], [], [], [], fun _ => none, fun _ => none⟩
  have len {f : Blind → ℕ} {o n} (h : ∀ x s, Leaves (fun r => f r.2 ≤ f s + (o x).toNat) (Tables.blind x s)) (hD : D.Calls o n) (z : f s₀ = 0) : worth D Tables.blind s₀ (f ·) ≤ n := by
    simpa [z] using count (I := fun _ => True) (Ψ := (f ·)) (δ := 1) (fun _ _ _ => RangeKeys.leaves_true _)
      (fun x s _ => mean_le _ fun r hr => by exact_mod_cast (mul_one (o x).toNat).symm ▸ fleaves (h x s) r hr) D hD (s := s₀) trivial
  have h1 := len (f := (·.asked.length)) (by
    rintro (z | _ | _ | _ | _) s <;> simp only [Tables.blind] <;> (try split_ifs) <;> first | exact le_rfl | exact leaves_map _ fun _ => le_rfl) hq rfl
  have h2 := len (f := (·.tried.length)) (by
    rintro (z | _ | _ | _ | _) s <;> simp only [Tables.blind] <;> (try split_ifs) <;> first | exact le_rfl | exact leaves_map _ fun _ => le_rfl) hu rfl
  have h3 := count (I := fun s => ∀ e, e ∉ s.tagged → s.own e = none) (Ψ := fun s => (s.probes.map (Tables.odds s.own)).sum) (δ := 1 / 2 ^ 256) ?_ ?_ D ht (s := s₀) fun _ _ => rfl
  · simp only [worth, mean_add] at h1 h2 h3 ⊢
    simp only [mean_const]
    refine (add_le_add (?_ : _ ≤ ((3 * u + 2 * q : ℕ) : ℝ≥0∞) / 2 ^ 256) h3).trans_eq (by push_cast; simp only [s₀, List.map_nil, List.sum_nil, div_eq_mul_inv]; ring)
    refine ((congrArg (mean _) (funext fun K => mean_comm ..)).trans (mean_comm ..)).trans_le ((mean_mono _ fun r _ => met_le r.2).trans ?_)
    push_cast
    simp only [div_eq_mul_inv, mean_mul_const, mean_add, mean_mul]
    gcongr
  · have keep {s : Blind} (h : ∀ e, e ∉ s.tagged → s.own e = none) (e) {M} (m : e ∈ M) (sub : s.tagged ⊆ M) :
        Leaves (fun r => ∀ e', e' ∉ M → r.2 e' = none) (look e s.own) := by
      unfold look
      cases s.own e
      · exact fun v e' c => (Tables.put_ne fun d => c (by rw [d]; exact m)).trans (h e' fun d => c (sub d))
      · exact fun e' c => h e' fun d => c (sub d)
    rintro (z | _ | _ | _ | _) s h <;> simp only [Tables.blind] <;> (try split_ifs) <;> first | exact h | exact leaves_map _ fun _ => h | skip
    · exact lf (keep h _ List.mem_cons_self (List.subset_cons_self ..))
    · exact lf (keep h _ ‹_› fun _ => id)
  · rintro (z | _ | _ | _ | _) s h <;> simp only [Tables.blind] <;> (try split_ifs) <;>
      first | exact (mean_pure ..).le.trans le_self_add | (rw [fmap, mean_map]; first | exact (odds_look ..).trans le_self_add | (dsimp only; exact (mean_const ..).le.trans le_self_add)) | skip
    rename_i c
    refine (mean_pure ..).le.trans ?_
    simp only [List.map_cons, List.sum_cons, Tables.odds, h _ c, Option.elim_none, Bool.toNat_true, Nat.cast_one, one_mul]
    exact (add_comm ..).le

end Refine.Freshet.Whole.Links
