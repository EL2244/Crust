import MoulinHelped.Proof.LinkFindTotalFirst
open Shared.Gauss
noncomputable section
namespace MoulinHelped.ByteBlame.Finding.Total
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Place MoulinHelped.ByteBlame.Road
open Common.Hop (avg_le_avg fixed_map fixed_pure val_ret val_draw val_ask)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Common.Hop (val)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {I : SessionId G} {T : Table G} {x : Vault G} {σ : Place.Half G} {e : ℕ}
variable {α : Type} {N : ℕ}

def fin (_ : α) (τ : Place.Half G × Ledger G) : ℝ≥0∞ := flag (τ.2.totals ∧ ¬ τ.1.2.misstep)
variable (k g N) in
def worth (p : Marked G α) (σ : Place.Half G) (ω : Ledger G) : ℝ≥0∞ := Hop.val (onHalf k g N) fin p (σ, ω)
theorem worth_call (x : Vault G) (f) (σ ω) : worth (α := α) k g N (.ask (.inl x) f) σ ω =
    avg (onH k g x σ) fun r => worth k g N (f r.1) r.2 ω := by
  unfold worth; rw [val_ask]; exact avg_map ..
theorem worth_mark (x : Mark G) (f) (σ ω) : worth (α := α) k g N (.ask (.inr x) f) σ ω = avg x.law fun y => worth k g N (f y) σ
    (ω.note g N σ.1.1 σ.2.firsts (seen g σ.1.2.1) (σ.1.2.1.disclosed.map (·.1)) x y) := by
  unfold worth; rw [val_ask]; exact avg_map ..
theorem lost (p : Marked G α) : ∀ σ ω, σ.2.misstep → worth k g N p σ ω = 0 := by
  induction p with
  | ret a => exact fun σ ω h => (val_ret ..).trans (if_neg fun u => u.2 h)
  | draw q f ih => exact fun σ ω h => (val_draw ..).trans ((congrArg _ (funext fun b => ih b σ ω h)).trans (avg_const ..))
  | ask x f ih =>
    intro σ ω h
    rcases x with x | x
    · rw [worth_call]
      refine le_antisymm ((law_mono (Ψ := fun _ => 0) fun r A => (ih _ _ _ ?_).le).trans (avg_const ..).le) zero_le
      rw [A.watch]; simp [Watch.note, h]
    · rw [worth_mark]; exact (congrArg _ (funext fun b => ih b σ _ h)).trans (avg_const ..)
theorem call_le {Φ : x.Reply × Place.Half G → ℝ≥0∞} {c} (h : ∀ r, After σ x r → Φ r ≤ c) : avg (onH k g x σ) Φ ≤ c :=
  (law_mono (Ψ := fun _ => c) h).trans (avg_const ..).le
theorem avg_le {β : Type} {q : PMF β} {Φ : β → ℝ≥0∞} {c} (h : ∀ b, Φ b ≤ c) : avg q Φ ≤ c := (avg_mono _ h).trans (avg_const ..).le
theorem live_of {t} (h : (σ.2.firsts.lookup e).map (·.1) = some I) (P : Poised σ.1.1 σ.2.firsts e t I) : Live e I σ :=
  ⟨h, P.2.1 ▸ P.1, P.2.2.1, P.2.2.2.1⟩
variable (k g N) in
def Point (p : Marked G α) (n : ℕ) : Prop := ∀ σ (ω : Ledger G) (c : ℕ), Inv σ →
  (∀ e ∈ ω.cur, (∀ I, ¬ Live e I σ) ∧ ((∀ y ∈ σ.2.firsts, y.1 ≠ e) → c = 1)) → worth k g N p σ ω ≤ flag (ω.totals = true) + (n + c : ℕ) * eps
variable (k g N) in
def Family (p : Marked G α) (n : ℕ) : Prop := ∀ σ e I T D (ω : Pts → Ledger G) (b : Bool), Inv σ → Live e I σ → Moving I.1 D →
  (∀ x, (ω x).cur = some e ∧ (ω x).totals = b) →
  avg (unif Pts) (fun x => worth k g N p (reset I (T + D x) σ) (ω x)) ≤ flag (b = true) + (n + 1 : ℕ) * eps
theorem up_to {a : ℝ≥0∞} {m n : ℕ} (h : m ≤ n) : a + m * eps ≤ a + n * eps := by gcongr
theorem Point.dead {p : Marked G α} {n} (h : Point k g N p n) {ω : Ledger G} (i : ¬ σ.2.misstep → Inv σ) (c : ω.cur = some e)
    (u : ¬ σ.2.misstep → (∃ y ∈ σ.2.firsts, y.1 = e) ∧ ∀ I, ¬ Live e I σ) : worth k g N p σ ω ≤ flag (ω.totals = true) + (n + 1 : ℕ) * eps := by
  by_cases m : σ.2.misstep
  · rw [lost p σ ω m]; exact zero_le
  · exact h σ ω 1 (i m) fun e' v => ⟨by cases c.symm.trans v; exact (u m).2, fun _ => rfl⟩
theorem family_next {p : Marked G α} {n} (h : Point k g N p n ∧ Family k g N p n) {D} {ω : Pts → Ledger G} {b : Bool}
    (i : ¬ σ.2.misstep → Inv σ ∧ (σ.2.firsts.lookup e).map (·.1) = some I) (m : Moving I.1 D) (c : ∀ x, (ω x).cur = some e ∧ (ω x).totals = b) :
    avg (unif Pts) (fun x => worth k g N p (reset I (T + D x) σ) (ω x)) ≤ flag (b = true) + (n + 1 : ℕ) * eps := by
  by_cases ms : σ.2.misstep
  · exact avg_le fun x => (lost p (reset I (T + D x) σ) _ ms).le.trans zero_le
  by_cases L : Live e I σ
  · exact h.2 σ e I T D ω b (i ms).1 L m c
  · refine avg_le fun x => (c x).2 ▸ h.1.dead (fun _ => (i ms).1.reset) (c x).1 fun _ => ⟨(mem_of_look (i ms).2).imp fun _ u => ⟨u.1, u.2.1⟩, fun J u => ?_⟩
    obtain rfl : J = I := Option.some.inj (u.look.symm.trans (i ms).2)
    exact L (live_reset.1 u)
theorem point_call (hG : G.Ok) {f : x.Reply → Marked G α} {n} (ih : ∀ y, Point k g N (f y) n ∧ Family k g N (f y) n) :
    Point k g N (.ask (.inl x) f) n := by
  intro σ ω c i hc
  rw [worth_call]
  by_cases draw : ∃ e l r, ω.cur = some e ∧ First x e l r ∧ σ.2.Steps σ.1.1 x ∧ σ.1.2.2.lookup (ridOf l.task r) = none ∧ Batch l.task ∧ l.apart = []
  · obtain ⟨e, l, r, he, F, st, no, b, ap⟩ := draw
    have new := i.new F st
    obtain rfl := (hc e he).2 new
    obtain ⟨a, ha, w, hs, ht, n0, -⟩ := first_run F st
    obtain ⟨p, rfl, h, n1⟩ := F
    obtain ⟨⟨z, s, t⟩, μ⟩ := σ
    obtain ⟨D, m⟩ := moving hG b
    obtain ⟨ν, K, hν⟩ := first_law (k := k) (g := g) (c := r) (p := p) h n1 i.born ha w n0 s
    have id (z : GameState G) : remapZ (fun _ a => a) z = z := by
      rw [remapZ, remap, show z.1.runs.mapIdx (fun _ a => a) = z.1.runs from List.ext_getElem? fun e => by simp]
    have hν' := hν (fun _ a => a) (fun _ => rfl) t; simp only [id, if_pos (show t.lookup _ = none from no), avg_map, tab_cons] at hν'
    rw [law_eq]; erw [hν']
    refine avg_le fun y => ?_
    rw [avg_shift (D := D)]
    refine avg_le fun T => ?_
    have A := after_first (c := r) (z := z) (p := p) (μ := μ) (s := s) (t := t) (s₁ := y.2) (nm := refill l T (y.1.lookup ·))
      (b := bodyAt z a l r T (y.1.lookup ·)) (K := K) h n1 ha n0 (.inr ⟨T, rfl⟩)
    have fs : (μ.note z s (.step l r p) .quiet).firsts = (e, ridOf l.task r, l) :: μ.firsts := by simp only [Watch.note, h, Sum.elim_inl, if_pos n1]
    refine le_trans (le_of_eq (congrArg _ (funext fun x => ?_))) (family_next (I := ridOf l.task r) (T := T) (ω := fun _ => ω)
      (ih (.sent (bodyAt z a l r T (y.1.lookup ·))))
      (fun u => ⟨i.next A u, by erw [fs]; simp⟩) m fun _ => ⟨he, rfl⟩)
    have sp : spin μ.firsts (ridOf l.task r) (T + D x) = fun _ a => a := funext fun e' => funext (spin_none (by
      simp only [sel, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
      exact fun y my u => by simpa [show t.lookup _ = none from no] using (i.tabs (ridOf l.task r) (keyed_rid (t := l.task) r b.1.2.1)).2 ⟨y, my, u.2⟩))
    have e1 := once_spin (I := ridOf l.task r) (T := T + D x) (z := z) (a := a) (c := r) (l := l) new T (y.1.lookup ·) (bodyAt z a l r T (y.1.lookup ·)) K
    rw [sp, id, ← fs] at e1
    have e2 : putT (ridOf l.task r) (T + D x) ((ridOf l.task r, T) :: t) = (ridOf l.task r, T + D x) :: t := by
      rw [putT, List.map_cons, if_pos rfl]; exact congrArg _ (putT_none no)
    simp only [body_shift hG b m ap hs ht (i.born a (List.mem_of_getElem? ha)).1, reset, e2, e1]; rfl
  refine call_le fun r A => ?_
  by_cases ms : r.2.2.misstep
  · rw [lost _ _ _ ms]; exact zero_le
  refine (ih r.1).1 r.2 ω c (i.next A ms) fun e he => ?_
  by_cases old : ∃ y ∈ σ.2.firsts, y.1 = e
  · exact ⟨fun J L => (hc e he).1 J (live_back i A ms old L), fun u => old.elim fun y v => (u y ((look_keeps i A ms old).2 v.1) v.2).elim⟩
  refine ⟨fun J L => ?_, fun _ => (hc e he).2 fun y m u => old ⟨y, m, u⟩⟩
  obtain ⟨y, my, u1, u2⟩ := mem_of_look L.look
  rcases firsts_cases i A ms with ⟨F, -⟩ | ⟨e', l, r', F, -, fs⟩
  · exact old ⟨y, F ▸ my, u1⟩
  obtain rfl := (List.mem_cons.1 (fs ▸ my)).resolve_right fun v => old ⟨y, v, u1⟩
  obtain rfl : e' = e := u1
  obtain rfl : ridOf l.task r' = J := u2
  refine draw ⟨e', l, r', he, F, (A.steps ms).2, Option.not_isSome_iff_eq_none.1 fun v => ?_, L.batch, (L.each _ my rfl).1⟩
  obtain ⟨y', my', u⟩ := (i.tabs (ridOf l.task r') (keyed_rid (t := l.task) r' L.batch.1.2.1)).1 v
  have := L.last
  rw [fs, List.filter_cons_of_pos (by simp), List.getLast?_cons_of_ne_nil (List.ne_nil_of_mem (List.mem_filter.2 ⟨my', by simpa using u⟩))] at this
  obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 this
  exact old ⟨w, List.mem_of_mem_filter (List.mem_of_getLast? hw), e⟩
theorem family_call (hG : G.Ok) {f : x.Reply → Marked G α} {n} (ih : ∀ y, Point k g N (f y) n ∧ Family k g N (f y) n) :
    Family k g N (.ask (.inl x) f) n := by
  intro σ e I T D ω b i L m hc
  simp only [worth_call]
  obtain ⟨y₀, m₀, u₀, v₀⟩ := mem_of_look L.look
  by_cases safe : Safe σ.2.firsts I x
  · simp only [law_put (show Keyed I from v₀ ▸ i.keyed y₀ m₀) safe i.lt]; rw [avg_comm]
    exact call_le fun r A => family_next (ih r.1) (fun u => ⟨i.next A u, (look_keeps i A u ⟨y₀, m₀, u₀⟩).1 ▸ L.look⟩) m hc
  have dead (u : ∀ x' r, After (reset I (T + D x') σ) x r → ¬ r.2.2.misstep → ∀ J, ¬ Live e J r.2) : (avg (unif Pts) fun x' =>
      avg (onH k g x (reset I (T + D x') σ)) fun r => worth k g N (f r.1) r.2 (ω x')) ≤ flag (b = true) + (n + 1 : ℕ) * eps :=
    avg_le fun x' => call_le fun r A => (hc x').2 ▸ (ih r.1).1.dead (i.reset.next A) (hc x').1 fun ms =>
      ⟨⟨y₀, (look_keeps i.reset A ms ⟨y₀, m₀, u₀⟩).2 m₀, u₀⟩, u x' r A ms⟩
  by_cases touch : ∃ l e', (x = .abort l ∨ ∃ c p, x = .step l c p) ∧ l.runBelow = .inl e' ∧ sel σ.2.firsts I e' ≠ none
  · obtain ⟨l, e', hx, h, s⟩ := touch
    exact dead fun x' r A ms => not_live i.reset A ms (live_reset.2 L) hx h s
  obtain ⟨l, r, p, e', rfl, h, n1, rfl⟩ : ∃ l r p e', x = .step l r p ∧ l.runBelow = .inl e' ∧ l.n = 1 ∧ ridOf l.task r = I := by
    by_contra no
    cases x with
    | step l r p => exact safe fun e' h => ⟨by_contra fun s => touch ⟨l, e', .inr ⟨r, p, rfl⟩, h, s⟩, fun u => no ⟨l, r, p, e', rfl, h, u⟩⟩
    | abort l => exact safe fun e' h => by_contra fun s => touch ⟨l, e', .inl rfl, h, s⟩
    | _ => exact safe trivial
  have F : First (.step l r p) e' l r := ⟨p, rfl, h, n1⟩
  have fs (z s μ y) : (Watch.note μ z s (.step l r p) y).firsts = (e', ridOf l.task r, l) :: μ.firsts := by
    simp only [Watch.note, h, Sum.elim_inl, if_pos n1]
  by_cases fine : σ.2.Steps σ.1.1 (.step l r p) ∧ l.apart = []
  swap
  · refine dead fun x' w A ms J u => fine ⟨?_, ?_⟩
    · rw [A.watch, reset, note_remap (spin_mild _)] at ms; exact by_contra fun v => ms (by simp [Watch.note, h, n1, v])
    · obtain rfl : J = ridOf l.task r := Option.some.inj (u.look.symm.trans ((look_keeps i.reset A ms ⟨y₀, m₀, u₀⟩).1 ▸ L.look))
      exact (u.each (e', _, l) (by rw [A.watch, fs]; exact List.mem_cons_self ..) rfl).1
  obtain ⟨st, ap⟩ := fine
  have new := i.new F st
  obtain ⟨a, ha, w, hs, ht, n0, -⟩ := first_run F st
  obtain ⟨⟨z, s, t⟩, μ⟩ := σ
  obtain ⟨ν, K, hν⟩ := first_law (k := k) (g := g) (c := r) (p := p) h n1 i.born ha w n0 s
  have has : (t.lookup (ridOf l.task r)).isSome := (i.tabs (ridOf l.task r) (keyed_rid (t := l.task) r L.batch.1.2.1)).2 ⟨y₀, m₀, v₀⟩
  have sn : sel μ.firsts (ridOf l.task r) e' = none := by_contra fun s => touch ⟨l, e', .inr ⟨r, p, rfl⟩, h, s⟩
  have each (x' : Pts) : (avg (onH k g (.step l r p) (reset (ridOf l.task r) (T + D x') ((z, s, t), μ))) fun w => worth k g N (f w.1) w.2 (ω x')) =
      avg ν fun y => worth k g N (f (.sent (bodyAt z a l r T (y.1.lookup ·)))) (reset (ridOf l.task r) (T + D x')
        ((once' z e' a r (refill l T (y.1.lookup ·)) (bodyAt z a l r T (y.1.lookup ·)) K, y.2, t), μ.note z s (.step l r p) .quiet)) (ω x') := by
    rw [law_eq]; simp only [reset, note_remap (spin_mild _)]
    erw [hν _ (spin_none sn)]
    simp only [putT_eq has, reduceCtorEq, if_false, avg_pure, tab_eq has, body_shift hG L.batch m ap hs ht (i.born a (List.mem_of_getElem? ha)).1,
      once_spin new T, fs]
    rfl
  simp only [each]; rw [avg_comm]
  refine avg_le fun y => family_next (ih _) (fun u => ?_) m hc
  have A := after_first (c := r) (z := z) (p := p) (μ := μ) (s := s) (t := t) (s₁ := y.2) (nm := refill l T (y.1.lookup ·))
    (b := bodyAt z a l r T (y.1.lookup ·)) (K := K) h n1 ha n0 (.inl ⟨rfl, has⟩)
  exact ⟨i.next A u, (look_keeps i A u ⟨y₀, m₀, u₀⟩).1 ▸ L.look⟩
theorem point_family (hG : G.Ok) (p : Marked G α) : ∀ n, Law.Calls isBegin p n → Point k g N p n ∧ Family k g N p n := by
  induction p with
  | ret a =>
    have one (σ ω) : worth k g N (.ret a : Marked G α) σ ω ≤ flag (ω.totals = true) := (val_ret ..).le.trans (by
      unfold fin flag; split_ifs with u v
      exacts [le_rfl, (v u.1).elim, zero_le, le_rfl])
    exact fun n _ => ⟨fun σ ω c _ _ => (one σ ω).trans le_self_add,
      fun σ e I T D ω b _ _ _ hc => avg_le fun x => (hc x).2 ▸ (one _ _).trans le_self_add⟩
  | draw q f ih =>
    refine fun n h => ⟨fun σ ω c i hc => (val_draw ..).le.trans ((avg_le_avg fun b m => (ih b n (h b m)).1 σ ω c i hc).trans (avg_const ..).le),
      fun σ e I T D ω b i L m hc => ?_⟩
    simp only [worth, val_draw]; rw [avg_comm]
    exact (avg_le_avg fun v mv => (ih v n (h v mv)).2 σ e I T D ω b i L m hc).trans (avg_const ..).le
  | ask x f ih =>
    intro n h
    rcases x with x | x
    · exact ⟨point_call hG fun y => ih y n (h.2 y), family_call hG fun y => ih y n (h.2 y)⟩
    cases x with
    | begin =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := h.1; omega⟩
      have pt (σ ω) (i : Inv σ) : worth k g N (.ask (.inr .begin) f) σ ω ≤ flag (ω.totals = true) + (n + 1 : ℕ) * eps := by
        rw [worth_mark]
        refine avg_le fun y => (ih y n (h.2 y)).1 σ _ 1 i ?_
        rintro _ ⟨⟩
        exact ⟨fun J L => let ⟨y, m, u, _⟩ := mem_of_look L.look; (i.lt y m).ne u, fun _ => rfl⟩
      exact ⟨fun σ ω c i _ => (pt σ ω i).trans (up_to (by omega)),
        fun σ e I T D ω b i _ _ hc => avg_le fun x => (hc x).2 ▸ (pt _ _ i.reset).trans (up_to (by omega))⟩
    | nu l₀ h₀ =>
      refine ⟨fun σ ω c i hc => ?_, fun σ e I T D ω b i L m hc => ?_⟩
      · rw [worth_mark]
        refine avg_le fun y => ((ih y n (h.2 y)).1 σ _ c i fun _ u => by cases u).trans_eq ?_
        congr 2
        simp only [Ledger.note]
        rw [decide_eq_false, Bool.or_false]
        rintro ⟨⟨e, he, J, hJ, P, -⟩, -⟩
        rw [show ω.cur = some e from he] at hJ
        exact (hc e he).1 J (live_of hJ P)
      · simp only [worth_mark]; rw [avg_comm]
        refine avg_le fun y => (avg_mono _ fun x => (ih y n (h.2 y)).1 _ _ 0 i.reset fun _ u => by cases u).trans ?_
        have lk : (σ.2.firsts.lookup e).map (·.1) = some I := L.look
        refine (avg_mono (F' := fun x => flag (b = true) + flag ((∀ j ∈ I.1.parties \ G.corrupt, ∃ y ∈ σ.2.firsts, y.2.1 = I ∧ y.2.2.party = j) ∧
            Find.Few I.1 ∧ Find.BadOf I.1 (Find.totalsOf I.1 (Finding.ownAt (reset I (T + D x) σ).1.1 (seen g σ.1.2.1) { l₀ with task := I.1 }
              (h₀.map fun e => ({ e.1 with task := I.1 }, e.2)) (runOf' σ.2.firsts I)))) + (n + 0 : ℕ) * eps) _ fun x => add_le_add_left ?_ _).trans ?_
        · simp only [Ledger.note, (hc x).1, (hc x).2, Option.bind_some, show (reset I (T + D x) σ).2 = σ.2 from rfl, lk, Option.elim_some]
          refine (flag_or ..).trans (add_le_add_right ?_ _)
          unfold flag; split_ifs with u v
          · exact le_rfl
          · obtain ⟨⟨_, -, _, ⟨⟩, P, -⟩, B⟩ := u; exact (v ⟨P.2.2.2.2, B⟩).elim
          exacts [zero_le, le_rfl]
        · have R := nu_rare (T := T) hG i L m (seen g σ.1.2.1) { l₀ with task := I.1 } (h₀.map fun e => ({ e.1 with task := I.1 }, e.2))
            (fun _ => ∀ j ∈ I.1.parties \ G.corrupt, ∃ y ∈ σ.2.firsts, y.2.1 = I ∧ y.2.2.party = j) fun _ u => u
          rw [Tool.Hyb.avg_add, Tool.Hyb.avg_add, avg_const, avg_const]
          refine (add_le_add_left (add_le_add_right R _) _).trans_eq ?_
          push_cast; ring
    | dr =>
      refine ⟨fun σ ω c i hc => ?_, fun σ e I T D ω b i L m hc => ?_⟩
      · rw [worth_mark]; exact avg_le fun y => (ih y n (h.2 y)).1 σ _ c i hc
      · simp only [worth_mark]; rw [avg_comm]
        exact avg_le fun y => (ih y n (h.2 y)).2 σ e I T D _ b i L m hc
end MoulinHelped.ByteBlame.Finding.Total
namespace MoulinHelped.ByteBlame.Finding
open MoulinHelped.ByteBlame.Finding.Total
theorem totals_rare : Totals := fun G k ok g N α B n h => avg_le fun x =>
  ((point_family ok.1 _ n (h _)).1 _ {} 0 ⟨fun _ m => (List.not_mem_nil m).elim, fun _ m => (List.not_mem_nil m).elim,
    fun _ m => (List.not_mem_nil m).elim, fun _ m => (List.not_mem_nil m).elim, fun J _ => by simp⟩ fun _ u => by cases u).trans_eq (by simp [flag, eps])
end MoulinHelped.ByteBlame.Finding
