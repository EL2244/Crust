import MoulinCores.Proof.Engine.Early.Plan

/-! # A call for weights under a digest costs the chance of a guess -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog
open scoped ENNReal
namespace Soon

section Tables
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (φ : α × σ → ℝ≥0∞)
/-- The value of a program with a table of its own. -/
def worth (x : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) (s : σ) : ℝ≥0∞ := mean (lawWith h (x.serve (keeps ν) T) s) fun r => φ (r.1.1, r.2)
theorem worth_left (c : Q) (k : R c → Prog (Q ⊕ Z) (Two R V) α) (T s) :
    worth ν h φ (.ask (.inl c) k) T s = mean (h c s) fun r => worth ν h φ (k r.1) T r.2 := mean_bind ..
theorem worth_right (z : Z) (k : V z → Prog (Q ⊕ Z) (Two R V) α) (T s) :
    worth ν h φ (.ask (.inr z) k) T s = mean (ro ν z T) fun r => worth ν h φ (k r.1) r.2 s := by
  rcases e : T z with _ | v
  · rw [ro_none ν e, mean_map]
    simp only [worth, Prog.serve, keeps, e]; exact mean_bind ..
  · rw [ro_some ν e, mean_pure]
    simp only [worth, Prog.serve, keeps, e]; rfl
theorem worth_early (z : Z) (x : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) (e : T z = none) (s) :
    worth ν h φ x T s = mean (ν z) fun v => worth ν h φ x (update T z (some v)) s := by
  induction x generalizing T s with
  | ret a => simp only [worth, Prog.serve, lawWith, mean_pure, mean_const]
  | draw l k ih =>
    have a (T) : worth ν h φ (.draw l k) T s = mean l fun b => worth ν h φ (k b) T s := mean_bind ..
    simp only [a]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b T e s)
  | ask c k ih =>
    rcases c with c | c
    · simp only [worth_left ν h φ c k]
      rw [mean_comm]; exact congrArg _ (funext fun r => ih _ T e _)
    simp only [worth_right ν h φ c k]
    by_cases hx : c = z
    · subst hx
      rw [ro_none ν e, mean_map]
      refine congrArg _ (funext fun v => ?_)
      rw [ro_some ν (by simp : update T c (some v) c = some v), mean_pure]
    · have u : ∀ v : V z, update T z (some v) c = T c := fun v => update_of_ne hx _ _
      rcases g : T c with _ | w
      · rw [ro_none ν g, mean_map]
        simp only [fun v => ro_none ν ((u v).trans g), mean_map]
        rw [mean_comm]
        refine congrArg _ (funext fun w => ?_)
        rw [ih w (update T c (some w)) (by rw [update_of_ne (Ne.symm hx)]; exact e)]
        refine congrArg _ (funext fun v => ?_)
        rw [update_comm (Ne.symm hx)]
      · rw [ro_some ν g, mean_pure, ih w T e]
        refine congrArg _ (funext fun v => ?_)
        rw [ro_some ν ((u v).trans g), mean_pure]
theorem ro_off {z z' : Z} {T : Tab V} {r} (hr : r ∈ (ro ν z T).support) (n : z' ≠ z) : r.2 z' = T z' := by
  rcases e : T z with _ | v
  · rw [ro_none ν e] at hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact update_of_ne n ..
  · rw [ro_some ν e] at hr
    rw [(PMF.mem_support_pure_iff ..).1 hr]
end Tables

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Z β α σ : Type} {B : Z → Type}
/-- The code of `labelled` for one call. -/
def label : (c : F.Heard Z ⊕ F.Labelled) → Prog ((F.Heard Z ⊕ Early) ⊕ F.Cell) (Two (Two (Heard.Reply F β B) (Early.Reply F)) Cell.Val)
    (Two (Heard.Reply F β B) Labelled.Reply c) :=
  let ask (c) := call (R := Two (Two (Heard.Reply F β B) (Early.Reply F)) Cell.Val) (.inl c)
  let cell (z : F.Cell) := call (R := Two (Two (Heard.Reply F β B) (Early.Reply F)) Cell.Val) (.inr z)
  fun
  | .inl c => ask (.inl c)
  | .inr (.digest a) => do if (← ask (.inr (.ready a)) : Prop) then some <$> cell (.inl a) else pure none
  | .inr (.weights g a v) => do
    if g = (← cell (.inl a) : F.Dg) then (← ask (.inr (.weights a v)) : Option _).elim (cell (.inr (g, a, v))) pure else cell (.inr (g, a, v))
theorem labelled_eq (P : F.Caller' Z β B α) : labelled P = aside Cell.law (P.via label) := by
  unfold labelled
  congr! 2

/-- Two hosts that differ in calls for weights before the attempt is ready. -/
theorem guess {h h' : (c : F.Heard Z ⊕ Early) → σ → PMF (Two (Heard.Reply F β B) (Early.Reply F) c × σ)} (Ready : σ → Name → Prop)
    (same : ∀ c s, h (.inl c) s = h' (.inl c) s) (ready : ∀ a s, h (.inr (.ready a)) s = .pure (Ready s a, s)) (ready' : ∀ a s, h' (.inr (.ready a)) s = .pure (Ready s a, s))
    (late : ∀ a v s, Ready s a → h (.inr (.weights a v)) s = h' (.inr (.weights a v)) s) (soon : ∀ a v s, ¬ Ready s a → h' (.inr (.weights a v)) s = .pure (none, s))
    (stays : ∀ c s a, Ready s a → ∀ r ∈ (h' c s).support, Ready r.2 a) {φ : α × σ → ℝ≥0∞} (one : ∀ r, φ r ≤ 1) (P : F.Caller' Z β B α) (e : ℕ)
    (hP : P.Calls (fun | .inr (.weights ..) => true | _ => false) e) (T : Tab (Cell.Val (F := F))) (s : σ) (hT : ∀ a, ¬ Ready s a → T (.inl a) = none) :
    worth Cell.law h φ (P.via label) T s ≤ worth Cell.law h' φ (P.via label) T s + e / Fintype.card F.Dg := by
  induction P generalizing e T s with
  | ret a => exact le_self_add
  | draw l k ih =>
    have a (h) : worth Cell.law h φ ((Prog.draw l k).via label) T s = mean l fun b => worth Cell.law h φ ((k b).via label) T s := mean_bind ..
    rw [a, a, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b e (hP b) T s hT
  | ask c k ih =>
    have next (r T s) (hT : ∀ a, ¬ Ready s a → T (.inl a) = none) {e'} (l : e - _ ≤ e') :
        worth Cell.law h φ ((k r).via label) T s ≤ worth Cell.law h' φ ((k r).via label) T s + (e' : ℕ) / Fintype.card F.Dg :=
      ih r e' ((hP.2 r).mono l) T s hT
    rcases c with c | a | ⟨g, a, v⟩
    · refine (worth_left ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (worth_left ..).symm))
      rw [same, ← mean_add_const]
      exact mean_mono _ fun r hr => next _ _ _ (fun a n => hT a fun y => n (stays _ s a y r hr)) (Nat.sub_le ..)
    · refine (worth_left ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (worth_left ..).symm))
      rw [ready, ready', mean_pure, mean_pure]
      by_cases y : Ready s a
      · simp only [bind_ret_left, if_pos y]
        refine (worth_right ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (worth_right ..).symm))
        rw [← mean_add_const]
        exact mean_mono _ fun r hr => next _ _ _ (fun b n => (ro_off _ hr (by rintro ⟨⟩; exact n y)).trans (hT b n)) (Nat.sub_le ..)
      · simp only [bind_ret_left, if_neg y]
        exact next _ _ _ hT (Nat.sub_le ..)
    · let own : Prog _ (Two (Two (Heard.Reply F β B) (Early.Reply F)) Cell.Val) α := .ask (.inr (.inr (g, a, v))) fun r => (k r).via label
      let asked : Prog _ (Two (Two (Heard.Reply F β B) (Early.Reply F)) Cell.Val) α :=
        .ask (.inl (.inr (.weights a v))) fun r => Option.elim r own fun w => (k w).via label
      have form (h : (c : F.Heard Z ⊕ Early) → σ → PMF (Two (Heard.Reply F β B) (Early.Reply F) c × σ)) :
          worth Cell.law h φ ((Prog.ask (.inr (.weights g a v)) k).via label) T s =
            mean (ro Cell.law (.inl a) T) fun r => worth Cell.law h φ (if g = r.1 then asked else own) r.2 s := by
        refine (worth_right ..).trans (congrArg _ (funext fun r => congrArg (worth Cell.law h φ · r.2 s) ?_))
        by_cases y : g = r.1
        · simp only [bind_ret_left, if_pos y]
          refine congrArg (Prog.ask (Sum.inl (Sum.inr (Early.weights a v)))) (funext fun o => ?_)
          cases o <;> rfl
        · simp only [bind_ret_left, if_neg y]; rfl
      have other (T s) (hT : ∀ a, ¬ Ready s a → T (.inl a) = none) {e'} (l : e - 1 ≤ e') :
          worth Cell.law h φ own T s ≤ worth Cell.law h' φ own T s + (e' : ℕ) / Fintype.card F.Dg := by
        refine (worth_right ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (worth_right ..).symm))
        rw [← mean_add_const]
        exact mean_mono _ fun r hr => next _ _ _ (fun b n => (ro_off (z' := .inl b) _ hr nofun).trans (hT b n)) l
      rw [form, form]
      by_cases y : Ready s a
      · rw [← mean_add_const]
        refine mean_mono _ fun r hr => ?_
        have hT' (b) (n : ¬ Ready s b) : r.2 (.inl b) = none := (ro_off _ hr (by rintro ⟨⟩; exact n y)).trans (hT b n)
        split_ifs
        · refine (worth_left ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (worth_left ..).symm))
          rw [late a v s y, ← mean_add_const]
          refine mean_mono _ fun u hu => ?_
          have hT'' (b) (n : ¬ Ready u.2 b) : r.2 (.inl b) = none := hT' b fun y => n (stays _ s b y u hu)
          obtain ⟨_ | w, u⟩ := u
          exacts [other _ _ hT'' (Nat.sub_le ..), next _ _ _ hT'' (Nat.sub_le ..)]
        · exact other _ _ hT' (Nat.sub_le ..)
      · obtain ⟨e, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by have : 1 ≤ e := hP.1; omega⟩
        rw [ro_none _ (hT a y), mean_map, mean_map]
        refine (mean_le_add_bad _ (B := fun t => g = t) (g' := fun t => worth Cell.law h φ own (@update _ _ (fun _ _ => propDecidable _) T (.inl a) (some t)) s)
          (fun _ => mean_le_one _ fun _ => one _) fun t _ n => (congrArg (worth Cell.law h φ · _ s) (if_neg n)).le).trans ?_
        rw [← worth_early _ _ _ _ _ _ (hT a y)]
        refine (add_le_add (other T s hT (e' := e) le_rfl) ((mean_ind_mono _ (E' := fun t => t ∈ ({g} : Set F.Dg)) fun t _ n => n.symm).trans
          (mean_unif_set _ 1 (by simp)))).trans (le_of_eq ?_)
        rw [add_assoc, ← ENNReal.add_div, Nat.cast_succ e, Nat.cast_one, worth_early _ _ _ (.inl a) _ _ (hT a y)]
        congr 2; funext t
        split_ifs
        · refine Eq.symm ((worth_left ..).trans ?_)
          rw [soon a v s y, mean_pure]; rfl
        · rfl

variable {Q : Type} {A : Q → Type} (ν : Vec 5 Short → PMF Pair) (N : Counts) (E : Ports F C C' Q A Z β B) (key : Key)
theorem then' {Q γ δ : Type} {A : Q → Type} {P : δ → Prop} (x : Prog Q A γ) {f : γ → Prog Q A δ} (h : ∀ a, Leaves P (f a)) : Leaves P (x >>= f) := by
  induction x with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem mapped {Q γ δ : Type} {A : Q → Type} {P : γ → Prop} {P' : δ → Prop} {x : Prog Q A γ} {f : γ → δ} (h : Leaves P x) (i : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> x) := by
  induction x with
  | ret a => exact i a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
/-- Requests stay listed. -/
theorem turn_orders (x) (s : F.Home C C') : Leaves (fun r => s.orders <+: r.2.orders) (turnWith ν N E key x s) := by
  have join {j o s'} (e : s.join N C j o = some s') : s.orders <+: s'.orders := by
    unfold Front.join at e
    dsimp only at e
    split at e <;> cases e
    show s.orders <+: (s.list o).orders
    unfold Front.list
    by_cases h : o ∈ s.orders
    · rw [if_pos h]
    · rw [if_neg h]; exact List.prefix_append ..
  have r := List.prefix_rfl (l := s.orders)
  rcases x with z | ⟨a, b⟩ | j | ⟨j, o | o⟩ | ⟨j, m⟩ | ⟨j, m⟩ | ⟨x, m⟩ | z <;> simp only [turnWith, turn]
  · split_ifs; exacts [then' _ fun _ => r, r]
  · split_ifs
    all_goals first | exact r | exact then' _ fun _ => r
  · split_ifs; exacts [r, then' _ fun g => by show s.orders <+: (Home.toFront (ite _ _ _)).orders; split_ifs <;> exact r]
  · split_ifs
    · split
      · exact r
      · exact then' _ fun _ => then' _ fun o => by cases o; exacts [r, join ‹_›]
    · exact then' _ fun _ => r
  · exact then' _ fun _ => r
  · split
    · split_ifs; exacts [then' _ fun o => by cases o <;> exact r, r]
    · exact r
  · show s.orders <+: (Home.toFront (Option.elim _ _ _)).orders
    cases s.runs j m <;> exact r
  · split_ifs
    · refine then' _ fun _ => ?_
      split; exacts [then' _ fun _ => r, r]
    · exact r
  · exact then' _ fun _ => r
theorem ready_mono {s s' : F.Front} {k k' : Steps p} {a} (h : s.Ready C k a) (o : s.orders <+: s'.orders) (l : ∀ j n, k j n ≤ k' j n) : s'.Ready C k' a := by
  obtain ⟨o', e, u, v, j, hj, z⟩ := h
  obtain ⟨t, ht⟩ := o
  exact ⟨o', by rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e], u, v, j, hj, z.trans_le (l ..)⟩
theorem le_took (s : F.Front) (k : Steps p) (i m j n) : k j n ≤ s.took k i m j n := by
  unfold Front.took
  cases s.runs i m with
  | none => exact le_rfl
  | some b =>
    simp only [Option.elim, Function.update]
    split_ifs with h
    · subst h; simp only [Function.update]; split_ifs with h
      · subst h; exact Nat.le_succ _
      · exact le_rfl
    · exact le_rfl
/-- An attempt stays ready. -/
theorem early_ready (always sent c s a) (h : s.1.Ready C s.2 a) : Leaves (fun r => r.2.1.Ready C r.2.2 a) (early ν N E always sent key c s) := by
  rcases c with ((z | x) | y) | b | ⟨b, v⟩
  · exact then' _ fun _ => h
  · cases x
    case engine z =>
      refine then' _ fun r => ready_mono h List.prefix_rfl fun j n => ?_
      show _ ≤ (Option.elim (sent z r) _ _ : Steps p) j n
      cases sent z r; exacts [le_rfl, le_took ..]
    all_goals exact mapped (turn_orders ν N E key _ s.1) fun r o => ready_mono h o fun _ _ => le_rfl
  · exact then' _ fun _ => h
  · exact h
  · simp only [early]; split_ifs; exacts [then' _ fun _ => h, h]
end Soon
open Soon

theorem guesses : Guesses := fun ν p F C C' X N P e hP => by
  have form (always) (s) : mean (lawWith (real X.profile).answer (playEarly ν N (F.mailPorts C C') always Mail.sent fun w => labelled (P w)) s) (fun r => ind r.1) =
      mean (ideal Stock.key) fun key => mean (opened key.2.1) fun w =>
        let g := under (under (real X.profile).answer (keeps fun _ : Bytes => unif Out)) (keeps (Table.law (R := F.rings)))
        worth Cell.law (under g (early ν N (F.mailPorts C C') always Mail.sent key)) (fun r => mean (lawWith g (accepts hashed 55 key.pub.pk r.1.1 r.1.2) r.2.2) fun y =>
          ind (y.1 ∧ r.2.1.1.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.1.1.desk.book.signed)) ((P w).via label) (fun _ => none)
          (({}, 0), fun _ => none, fun _ => none, s) := by
    rw [playEarly, @Normal.mean_aside (drawsBy ν), @Normal.mean_aside (drawsBy ν)]
    simp only [mean_lawWith_sample_seq]
    refine congrArg _ (funext fun key => congrArg _ (funext fun w => ?_))
    rw [mean_lawWith_seq, mean_lawWith_serve, labelled_eq, aside, mean_lawWith_map, worth]
    refine congrArg _ (funext fun r => ?_)
    simp only [mean_lawWith_seq, mean_lawWith_pure]
  rw [onMessagesAnytime, onMessagesEarly, Env.pr_eq_mean, Env.pr_eq_mean, add_comm]
  refine (toReal_le_add (e := e / Fintype.card F.Dg) (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _)
    (ENNReal.div_ne_top (by simp) (by simp)) ?_).trans_eq (by rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast])
  simp only [form, ← mean_add_const]
  refine mean_mono _ fun s _ => mean_mono _ fun key _ => mean_mono _ fun w _ => guess (fun u a => u.1.1.Ready C u.1.2 a) (fun c u => ?_)
    (fun _ _ => PMF.pure_map ..) (fun _ _ => PMF.pure_map ..) (fun a v u y => ?_) (fun a v u y => ?_) (fun c u a y r hr => ?_)
    (fun _ => mean_le_one _ fun _ => ind_le_one _) _ e (Calls.of_le (by rintro (_ | _ | _) <;> exact id) (hP w)) _ _ fun _ _ => rfl
  · rcases c with (_ | x) | _
    exacts [rfl, by cases x <;> rfl, rfl]
  · simp only [under, early, y, or_true]
  · simp only [under, early, y, or_self, if_false]; exact PMF.pure_map ..
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lawWith_leaves (early_ready ν N _ key _ _ c u.1 a y) _ z hz

end MoulinCores.Run
