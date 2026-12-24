import Gyre.Records.Proof.RelabelCode
import Gyre.Records.Proof.Scrub
/-! # A move other than a dealing, in game 3 and in game 4 -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask rowsOf dealt slice pick)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type} {g : Whole p π} {wd : Batch p π → Script p π → ℕ} {keys : ℕ → Party p → Key} {enc : Text p π → Bytes}
  {z : Seeds p.N π} {ω : Coins p} {m : Mem p π} {f : Full p π} {T : Big p π} {u : Full p π × Big p π}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

variable (g wd keys enc z ω) in
structure Link (t : Mem p π × Big p π) (u : Full p π × Big p π) : Prop where
  book : u.1.shadow.book = t.1.book
  side : Side keys ω t.1 u.1.shadow
  good : Good (readerL g keys z t.1) enc t.1.state (t.1.book, t.2)
  listed : Listed g u.1.shadow
  trs : Trs u.1.shadow t.1.state
  given : ∀ a ∈ t.1.book.signed, Gifts enc u.1.shadow a
  tabs : Tables' g wd keys u.1.shadow u.1.loose t.2 u.2
def Worse (u : Full p π × Big p π) : Prop := u.1.clash ∨ Over u.1
theorem Link.st (h : Link g wd keys enc z ω (m, T) u) : St g wd keys u.1 T u := ⟨.refl h.listed, rfl, h.tabs⟩
theorem Link.heads (h : Link g wd keys enc z ω (m, T) u) : ∀ a ∈ m.book.signed, Heads enc m.state a := fun a ha sid k e =>
  h.good.signed a.1 (.head sid k) (by rw [← e]; exact ha)
theorem Link.src (h : Link g wd keys enc z ω (m, T) u) {s'} (w : Wider u.1.shadow s') : ∀ a ∈ m.book.signed, Src enc m.state s' a :=
  fun a ha => ⟨h.heads a ha, (h.given a ha).wider w⟩
theorem deep_then (c : Sim p π α) (k : α × Full p π → β × Full p π) :
    (lawWith (hostG g) (deep c u.1 >>= fun y => pure (k y)) u.2).map (fun r => (r.1.1, r.1.2, r.2)) =
      (RR g c u).map fun r => ((k (r.1, r.2.1)).1, (k (r.1, r.2.1)).2, r.2.2) := by
  rw [bind_pure_comp, lawWith_map, RR, PMF.map_comp, PMF.map_comp]; rfl
theorem ghost_ahead {Rel : γ → β × Full p π × Big p π → Prop} {A : PMF γ} (h : St g wd keys f T u) (mv : Move p π) {k : Unit → Sim p π β}
    (hk : ∀ u', St g wd keys f T u' → (∀ x M n D hd σ a, f.shadow.state.procs[mv.proc]? = some x → x.members = some M → mv = .test n D hd σ a →
      ¬ MissV u'.1.shadow (x.job, M.1) ⟨D, hd, []⟩ → (trView u'.1.shadow (x.job, M.1) ⟨D, hd, []⟩).isSome) → Coupled Rel 1 0 A (RR g (k ()) u')) :
    Coupled Rel 1 0 A (RR g (ahead mv >>= k) u) := by
  unfold ahead
  split
  · rw [bind_map_left]
    exact ghost h (Tri.task h.grown.listed _) (Fo.task u.1.shadow _).flat (leaves_true _) (fun _ _ a => a.1)
      fun _ u' _ _ c => hk u' c fun _ _ _ _ _ _ _ _ _ e => by cases e
  · rw [bind_map_left]
    exact ghost_both h (fun _ _ u' c _ _ => hk u' c fun _ _ _ _ _ _ _ _ _ e => by cases e) fun u' c _ => hk u' c fun _ _ _ _ _ _ _ _ _ e => by cases e
  · rename_i n D hd _ _
    rw [bind_assoc, RR_get, h.grown.state]
    cases e : f.shadow.state.procs[n]? with
    | none => exact hk u h fun _ _ _ _ _ _ _ e' => by cases e.symm.trans e'
    | some x =>
      cases eM : x.members with
      | none => simp only [eM]; exact hk u h fun _ _ _ _ _ _ _ e' e'' => by cases e.symm.trans e'; cases eM.symm.trans e''
      | some M =>
        simp only [eM, bind_map_left]
        refine ghost_view h fun o u' c _ e1 e2 => hk u' c fun _ _ _ _ _ _ _ e' e'' e3 d => ?_
        cases e.symm.trans e'; cases eM.symm.trans e''; cases e3
        rw [← e1]; cases o; exact (d (e2 rfl)).elim; rfl
  · next _ _ n2 => exact hk u h fun _ _ _ _ _ _ _ _ _ e => (n2 _ _ _ _ _ e).elim
theorem Moved.sdealer {s s' : Shadow p π} {n Y} (h : Moved keys s.state n Y s'.state) : s'.dealer = s.dealer := by
  funext sid i
  rw [Shape.sdealer, Shape.sdealer]
  cases e : s.state.dealer sid i with
  | none =>
    cases e' : s'.state.dealer sid i with
    | none => rfl
    | some w => obtain ⟨x, hx⟩ := h.old _ _ _ e'; rw [e] at hx; cases hx
  | some w =>
    obtain ⟨y, hy, k⟩ := h.grows.dealer e
    obtain ⟨-, -, -, -, h5⟩ := dealer_iff.1 e
    obtain ⟨-, a, b⟩ := k.dealt (by cases c : w.2.members <;> simp_all)
    simp [hy, a, b]
theorem sieve_test {s : State p π} {mv : Move p π} {n D h σ a} (e : sieve s mv = .test n D h σ a) : mv = .test n D h σ a := by
  unfold sieve at e; repeat' split at e
  all_goals first | exact e | cases e
theorem link_drive [Countable π.kem.EK] (inj : Injective enc) (h : Link g wd keys enc z ω (m, T) u) (mv : Move p π)
    (hm : ∀ n M e a b, mv = .deal n M e a b → m.state.procs[n]? = none) :
    Coupled (fun r r' => Over r'.2.1 ∨ r.1.1.1 = r'.1 ∧ r'.2.1.clash = u.1.clash ∧ (∃ Y, Moved keys m.state mv.proc Y r.1.1.2) ∧
        Link g wd keys enc z ω ({ m with state := r.1.1.2, book := r.1.2 }, r.2) r'.2) 1 0
      (LL g (inside 3 z keys m (drive enc Γ H E (strict 3 m mv) m.state)) T) (RR g (do
        ahead mv
        let (o, t) ← trueRun z wd ω m.gifts (drive enc Γ H E (strict 3 u.1.mem mv) u.1.shadow.state)
        modify fun s => { s with state := t }
        pure o) u) := by
  have hs : m.state = u.1.shadow.state := h.side.state
  have e : strict 3 u.1.mem mv = strict 3 m mv := by simp [strict, Full.mem, ← hs, ← h.side.opened]
  have hp : (strict 3 m mv).proc = mv.proc := by unfold strict; split; rfl; exact sieve_proc ..
  have hm' : ∀ n M e a b, strict 3 m mv = .deal n M e a b → m.state.procs[n]? = none :=
    fun n M e a b e' => hm n M e a b (by unfold strict at e'; split at e'; exact e'; exact sieve_deal e')
  rw [e, ← hs, LL_inside]
  refine ghost_ahead h.st mv fun u' st hv => ?_
  obtain ⟨Y, h1⟩ := path_drive_gifts (enc := enc) (S := Src enc m.state u'.1.shadow) (Γ := Γ) (H := H) (E := E) h.side.fine (strict 3 m mv) hm'
  have h2 := drive' (g := g) (keys := keys) (enc := enc) (Γ := Γ) (H := H) (E := E) (strict 3 m mv) hm' (h.trs.wider st.grown.wider)
    (fun d hd => h.good.depth_held (h.good.disk d hd))
    (fun x M hx hM => ⟨h.side.fine, dealer_iff.2 ⟨((h.side.fine _ _ hx).2.2.1 M hM).1, hx, rfl, rfl, by rw [hM]; rfl⟩,
      (h.good.procs _ _ hx).keys M hM, (h.good.procs _ _ hx).script⟩)
    fun x M k D hd σ a hx hM e' c => hv x M k D hd σ a (by rw [← hs, ← hp]; exact hx) hM
      (by unfold strict at e'; split at e'; exact e'; exact sieve_test e') fun ⟨i, hi, k', hk, d⟩ => by
        obtain ⟨y, hy, o⟩ := (c i k' hk).resolve_left hi _ _ rfl
        exact d ⟨_, by rw [sdealer, st.grown.state, ← hs, hy]; rfl, o⟩
  rw [RR_bind, ← PMF.bind_pure_comp]
  refine cthen (coupled_supp (code_couples (f := u'.1) (S := Src enc m.state u'.1.shadow) (Path.both h1 h2 fun _ _ a => a.1)
    (fun i a c => ⟨fun sid k e => by obtain ⟨t, rfl, d⟩ := c.1.1; exact (d _ _ (inj e)).elim, fun sid V P e => by
      obtain ⟨t, rfl, d⟩ := c.1.2
      obtain ⟨x, hx, M, hM, rfl, -, gv⟩ := d _ _ _ (inj e)
      exact ((h.trs.wider st.grown.wider).1 _ x hx).imp_right fun k => k M hM V gv.2.2.1⟩) (fun _ c => c.2) (fun _ _ a => ⟨a, trivial⟩)
    (fun x r a => ⟨trivial, by cases x <;> first | trivial | exact fun d => a.trans (if_pos d)⟩) (h.side.grown st.grown)
    ⟨by rw [st.grown.eq]; exact h.book, h.src st.grown.wider, (Grown.refl st.grown.listed).moved, rfl, st.tabs⟩)) ?_
  rintro ⟨⟨o, t⟩, b, T'⟩ ⟨⟨o', t'⟩, v⟩ ⟨c, hr, -⟩
  dsimp only [comp]
  rw [RR_bind, RR_modify, PMF.pure_bind, RR_pure]
  rcases c with c | ⟨c, ⟨mo, tr⟩, sb⟩
  · exact Coupled.pure (.inl c)
  cases c
  have mv' := st.grown.moved.trans sb.moved
  have de : ({ v.1.shadow with state := t } : Shadow p π).dealer = v.1.shadow.dealer :=
    Moved.sdealer (by rw [mv'.state, ← hs]; exact mo)
  have wd : Wider v.1.shadow { v.1.shadow with state := t } := ⟨List.prefix_refl _, fun _ _ _ hx => by rw [de]; exact hx⟩
  refine Coupled.pure (.inr ⟨rfl, sb.clash.trans st.clash, ⟨Y, hp ▸ mo⟩, sb.book, ⟨rfl, h.side.opened.trans mv'.opened.symm, mo.fine,
    fun sid i w hw l => ?_⟩, good_move (m := m) (T := T') ?_, mv'.listed, (tr.wider sb.moved.wider).wider wd,
    fun a ha => ((sb.heads a ha).2.wider sb.moved.wider).wider wd, sb.tabs.widen wd de fun _ => id⟩)
  · obtain ⟨x, hx⟩ := mo.old _ _ _ hw
    exact (h.side.moved mv').dealt _ _ _ hx l
  · by_cases k : (strict 3 m mv).kind = 3
    · obtain ⟨n, M, e, a, b', c⟩ : ∃ n M e a b, strict 3 m mv = .deal n M e a b := by
        generalize strict 3 m mv = y at k; cases y <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases k
      rw [c, drive_deal, hm' _ _ _ _ _ c] at hr
      cases (PMF.mem_support_pure_iff ..).1 hr; exact h.good
    · exact (drive_good inj h.good k hr).1
end Gyre.Records.Shape
