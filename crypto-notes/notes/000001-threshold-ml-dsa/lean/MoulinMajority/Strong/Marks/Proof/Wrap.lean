import MoulinMajority.Strong.Marks.Statement
import MoulinMajority.Strong.Marks.Proof.Equal
/-! # The win by marks as a win of the first game -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Marks
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open Moulin.Proof.Chain (Cover one)
open Moulin.Proof.Chain.Dither (rd pickOf pickAt)
open Shared.Gauss.Core (muOf highOf support_fixed avg_map avg_bind')
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg chance_on comp_on fixed_bind fixed_map fixed_pure)
open scoped ENNReal
open IdealSigner (Call)
open Moulin.Proof.OneKey (omega0 fixed_play avg_le_maps Upper)
open MoulinMajority.OnBytes (Cells cellLaw)
attribute [local irreducible] pickOffset least Moulin.Proof.moved first weigh
variable (C : Caps)

/-- A point off the released ones, or two points with one mark. -/
def Apart (B : Book) (l : List (Sig × Bytes)) : Prop := Off B.released l ∨ ∃ x ∈ l, ∃ y ∈ l, x.2 ≠ y.2 ∧ x.1.ct = y.1.ct
theorem leaves (B : Caller) : (Reduction.core C .first true).chance ((Reduction.keyFree C).run (wrap C Apart B)) ≤
    (booked C).chance ((keyFree C).run B) + (clashing C).chance ((keyFree C).run B) := by
  obtain ⟨p, e, hp⟩ := core_wrap C .first true Apart B
  obtain ⟨p', e', hp'⟩ := below_eq C (fun o : ℕ × Many => if o.1 = 0 then o.2 else ([], [])) (opening.map fun y => (y.1, y.2.2, Book.empty))
    (bookHost C) (fun o σ => (· && decide (∀ n ∈ σ.1.named, Chain.Good n.1 σ.1.A)) <$> someAt C (· ∉ σ.2.released) o σ.1) B
  obtain ⟨p'', e'', hp''⟩ := below_eq C (fun o : ℕ × Many => if o.1 = 0 then o.2 else ([], [])) (opening.map fun y => (y.1, y.2.2, Book.empty))
    (bookHost C) (fun _ σ => twoMarks σ) B
  have st (g : Bytes → Out) : fixed g ((fun y => (y.1, y.2, Book.empty)) <$> KeyOnly.start) =
      fixed g (sample (opening.map fun y => (y.1, y.2.2, Book.empty))) := by
    simp only [KeyOnly.start, fixed_map, fixed_bind, OneKey.fixed_sample', fixed_pure, opening, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      PMF.pure_map, comp_def]; rfl
  refine e.trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) ((on_first st ..).trans e') ((on_first st ..).trans e'')).symm)
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
    (le_of_le_of_eq (Hop.lazy_le cellLaw _ _ _ 1 0 fun G => (hp G).trans ?_) (by rw [one_mul, add_zero]))
  rw [one_mul, add_zero, hp', hp'', avg_map, avg_map]
  simp only [avg_eq_mean, ← mean_add, ← val_add]
  simp only [← avg_eq_mean]
  refine avg_le_avg fun y hy => avg_le_avg fun ω _ => val_le_rel (fun (s : Notes × Upper × Pair × Chain.State) (t : Upper × Chain.State × Book) =>
    s.2.1 = t.1 ∧ s.2.2.2 = t.2.1 ∧ Tracks s.1.1 t.1 t.2.1 ∧ (Chain.Apart t.2.1.A → s.1.2 = t.2.2)) ?_ ?_ _ _ _ ?_
  · rintro o ⟨⟨w, B⟩, u, s, st⟩ ⟨u', st', B'⟩ ⟨(rfl : u = u'), (rfl : st = st'), h, hB⟩
    refine ind_le_of fun ⟨⟨z, k, hk, c⟩, n, hn, good⟩ => ?_
    obtain rfl : B = B' := hB (good trivial).2
    rw [h.key.1, show st.named = some n from hn] at hk
    cases hk
    by_cases off : Off B.released (marksAt C (rd (fun y => G (.inr y)) st.set) (st.pk n.2) o.2)
    · refine le_add_right ?_
      rw [fixed_map, fixed_someAt, PMF.pure_map, if_pos z, decide_eq_true ⟨n, hn, c.1, off⟩,
        decide_eq_true fun n' hn' => Option.some.inj (hn.symm.trans hn') ▸ good trivial]
      exact (PMF.pure_apply_self _).ge
    · obtain ⟨x, hx, y, hy, ne, e⟩ := c.2.resolve_left off
      refine le_add_left ?_
      rw [fixed_twoMarks]
      refine pure_true ⟨x.2, not_not.1 fun a => off ⟨x, hx, a⟩, y.2, not_not.1 fun a => off ⟨y, hy, a⟩, ne, ?_⟩
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hx
      obtain ⟨σ', hσ', rfl⟩ := List.mem_map.1 hy
      exact (c.1 σ hσ).1.2.symm.trans (e.trans (c.1 σ' hσ').1.2)
  · rintro x ⟨⟨w, B⟩, u, s, st⟩ ⟨u', st', B'⟩ F F' ⟨(rfl : u = u'), (rfl : st = st'), h, hB⟩ le
    rw [noted, over_beside C G (beside_core C .first), over_beside C G (beside_book C), PMF.map_comp]
    refine avg_le_maps _ _ le fun r hr => ⟨rfl, rfl, ?_⟩
    have a := tracks C G _ x h r hr
    have e : (lifted (fun σ x y => (y.2, σ.2.note y.2 x y.1)) (fun σ s => (s, σ.2)) (st, B') x r.1 r.2.2).1 = r.2.2 := by
      rcases x with _ | _ | ⟨_ | _, _ | _ | _ | _ | _⟩ <;> rfl
    simp only [comp, lifted_core, e]
    refine ⟨trivial, a.1, fun ap => ?_⟩
    replace ap : Chain.Apart st.A := by rw [← show r.2.2.A = st.A from a.2]; exact ap
    obtain rfl : B = B' := hB ap
    exact congrArg Prod.snd (note_agrees C G x h ap B r hr)
  · obtain ⟨A, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨rfl, rfl, ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩, fun _ => rfl⟩


/-! ## The book and the released marks -/
def markOn : Box.Stage → Option Bytes | .opened _ _ (some p) => some p.ct | .gated _ _ (some p) .. => some p.ct | _ => none
variable (g : (z : Ora) → z.Ans)
structure Marked (t : Attempts) (B : Book) (rel : List (ℕ × Bytes)) : Prop where
  released : ∀ x ∈ B.released, (0, x.take 64 ++ take 48 (g (.h x))) ∈ rel
  opened : ∀ a τ ct, t.get a.1 a.2 = some τ → markOn τ.stage = some ct → ∀ x ∈ B.opened a, take 48 (g (.h x)) = ct
theorem use_marked {k : KeyState} {pk T B rel rel'} (hl : k.live = some (pk, T)) (a : Tally C k.tries B rel) (b : Marked g k.tries B rel') (u) :
    ∀ r ∈ (fixed g (IdealSigner.use C (fun y => call (Ora.h y)) k.cls.row k.s pk u k.tries)).support, ∀ y ∈ r,
      Marked g y.2 (noteAt (fun y => g (.h y)) (fun y => g (.h y)) (⟨some k.cls, omega0 k, k.live⟩, B) (.under 0 (.use u)) (some y.1))
        (shown [k] (.under 0 (.use u)) (some y.1) ++ rel') := by
  intro r hr
  have moved {no i τ τ' mus} {B' : Book} {rel''} (h : k.tries.get no i = some τ) (x : ∀ x ∈ B'.released, (0, x.take 64 ++ take 48 (g (.h x))) ∈ rel'')
      (off : ∀ a ≠ (no, i), B'.opened a = B.opened a) (hon : ∀ ct, markOn τ'.stage = some ct → ∀ x ∈ B'.opened (no, i), take 48 (g (.h x)) = ct) :
      Marked g { k.tries.put no i τ' with mus := mus } B' rel'' := ⟨x, fun a y ct hy e => by
    rw [get_put h] at hy
    split_ifs at hy with c
    · cases hy; exact c ▸ hon ct e
    · rw [off a c]; exact b.opened a y ct hy e⟩
  cases u with
  | block no x =>
    simp only [IdealSigner.use] at hr
    revert r; refine support_fixed g ?_
    split_ifs
    swap; · exact nofun
    intro _ _; rintro _ ⟨⟩
    refine ⟨b.released, fun a y ct hy e => b.opened a y ct ?_ e⟩
    simp only [Attempts.get, List.lookup_append] at hy ⊢
    rcases hb : k.tries.blocks.lookup a.1 with _ | f <;> rw [hb] at hy
    · rw [Option.none_or, List.lookup_cons] at hy
      split at hy
      · cases hy; cases e
      · cases hy
    · exact hy
  | commit no i m W =>
    simp only [IdealSigner.use] at hr
    split at hr
    swap; · cases (PMF.mem_support_pure_iff ..).1 hr; exact nofun
    rename_i h
    split_ifs at hr with c
    swap; · cases (PMF.mem_support_pure_iff ..).1 hr; exact nofun
    rw [fixed_bind, fixed_mu (H := fun y => g (.h y)) fun _ => rfl, PMF.pure_bind, fixed_bind, ← Chain.SetAt.via_steer,
      OneKey.fixed_via' g (fun y => g (.h y)) fun _ => rfl,
      show fixed _ (pickOffset _ call _ _ _) = _ from Chain.Dither.fixed_steer _ _ _ (fun _ => none) _ _, PMF.pure_bind] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    rintro _ ⟨⟩
    simp only [noteAt, hl, Option.elim, Option.getD_some]
    refine moved h b.released (fun b hb => update_of_ne hb ..) fun ct e => ?_
    simp only [Book.put, update_self]
    revert e
    simp only [pickOf, pickAt]
    cases first _ with
    | none => nofun
    | some j =>
      rintro e _ ⟨⟩
      simp only [Option.map_some, markOn, Option.some.injEq, rd, Option.getD_none, points] at e
      simp only [point]; exact e
  | test no i c =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    split
    swap; · exact nofun
    rename_i mu w p h
    rintro _ ⟨⟩
    refine moved (mus := k.tries.mus) h b.released (fun _ _ => rfl) fun ct e => b.opened (no, i) _ ct h ?_
    cases p
    · cases e
    · exact e
  | release no i =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    split
    swap; · exact nofun
    rename_i mu w p c v h
    split_ifs
    · rintro _ ⟨⟩
      obtain ⟨x, hx, e⟩ := a.opened (no, i) _ mu h rfl
      refine moved (mus := k.tries.mus) h (fun y hy => ?_) (fun _ _ => rfl) nofun
      simp only [noteAt, Book.show, show B.opened (no, i) = some x from hx, Option.toList_some, List.singleton_append, List.mem_cons] at hy
      simp only [shown, List.getElem?_cons_zero, Option.bind_some, h, Option.map_some, List.singleton_append, List.mem_cons]
      exact hy.imp (fun z => by rw [z, e, b.opened (no, i) _ p.ct h rfl x hx]) (b.released y)
    · rintro _ ⟨⟩
      exact moved (mus := k.tries.mus) h b.released (fun _ _ => rfl) nofun
    · exact nofun
def Both (σ : List KeyState × List (ℕ × Bytes)) (s : Notes × List KeyState) : Prop :=
  ∃ rel, Follows C (σ.1, rel) s ∧ ∀ k, σ.1 = [k] → Marked g k.tries s.1.2 σ.2
theorem both (hC : C.keys = 1) (x : Call) {σ s} (h : Both C g σ s) :
    ∀ r ∈ (fixed g (IdealSigner.answer C (IdealSigner.step C) x σ.1)).support, Both C g (r.2, shown σ.1 x r.1 ++ σ.2)
      ((learnAt (fun r => g (.a r)) s.1.1 x r.1, noteAt (fun y => g (.h y)) (fun y => g (.h y)) s.1 x r.1), r.2) := by
  obtain ⟨l, rel'⟩ := σ
  obtain ⟨⟨w, B⟩, _⟩ := s
  obtain ⟨rel, h, m⟩ := h
  intro r hr
  refine ⟨_, follows C g hC x h r hr, fun k' e => ?_⟩
  have none' (κ y) (e : l = [k']) : Marked g k'.tries (noteAt (fun y => g (.h y)) (fun y => g (.h y)) (w, B) (.under κ y) none)
      (shown l (.under κ y) none ++ rel') := by
    rw [note_none, show shown l (.under κ y) none = [] by rcases y with _ | _ | _ | _ | (_ | _ | _ | _) <;> rfl]; exact m k' e
  rcases x with z | cls | ⟨κ, y⟩
  · cases (PMF.mem_support_pure_iff ..).1 hr; exact m k' e
  · simp only [IdealSigner.answer, hC] at hr
    rcases h.2 with ⟨⟨⟩, ⟨⟩⟩ | ⟨k, ⟨⟩, -⟩
    · rw [if_pos (by simp), fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨s, -, rfl⟩ := hr
      cases e; exact ⟨nofun, nofun⟩
    · rw [if_neg (by simp)] at hr
      cases (PMF.mem_support_pure_iff ..).1 hr; exact m k' e
  rcases h.2 with ⟨⟨⟩, ⟨⟩⟩ | ⟨k, ⟨⟩, ⟨⟩, -, -, a⟩
  · cases (PMF.mem_support_pure_iff ..).1 hr; cases e
  rcases κ with _ | κ
  swap; · cases (PMF.mem_support_pure_iff ..).1 hr; exact none' _ _ e
  simp only [IdealSigner.answer, List.getElem?_cons_zero, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨_ | v, hv, rfl⟩ := hr
  · exact none' _ _ e
  obtain rfl : v.2 = k' := List.head_eq_of_cons_eq e
  by_cases h0 : y ≠ .publish ∧ ∀ u, y ≠ .use u
  · obtain ⟨e, -⟩ := support_fixed g (step_seen C h0.1 h0.2 k) _ hv v rfl
    have : shown [k] (.under 0 y) (some v.1) = [] := by cases y <;> first | rfl | exact (h0.2 _ rfl).elim
    dsimp only; rw [note_other h0.2, this, e]; exact m k rfl
  by_cases h1 : y = .publish
  · subst h1
    simp only [IdealSigner.step] at hv
    split at hv
    swap; · cases (PMF.mem_support_pure_iff ..).1 hv
    simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
    obtain ⟨A, -, qm, -, ⟨⟩⟩ := hv
    exact m k rfl
  · obtain ⟨u, rfl⟩ : ∃ u, y = .use u := by simpa [h1] using h0
    simp only [IdealSigner.step] at hv
    split at hv
    swap; · cases (PMF.mem_support_pure_iff ..).1 hv
    rename_i pk T hl
    rw [fixed_map, PMF.mem_support_map_iff] at hv
    obtain ⟨_ | y, hy, ⟨⟩⟩ := hv
    exact use_marked C g hl a (m k rfl) u _ hy y rfl
variable {g} in
theorem fixed_idealWins {o : ℕ × Many} {σ : List KeyState × List (ℕ × Bytes)} {k} (h : σ.1[o.1]?.bind (·.live) = some k) :
    fixed g (idealWins o σ) = .pure (decide ((∀ x ∈ o.2.2, okAt (fun y => g (.h y)) k.1 o.2.1 x) ∧
      Beats (fun ct => (o.1, muOf (fun y => g (.h y)) k.1 o.2.1 ++ ct) ∈ σ.2) o.2.2)) := by
  have e (y : Bytes) : fixed g (call (Box.Ora.h y) : Box.X Out) = .pure (g (.h y)) := rfl
  simp only [idealWins, h, Option.elim, fixed_bind, fixed_mapM (fixed_accepts e k.1 o.2.1), fixed_mu e, PMF.pure_bind, fixed_pure,
    List.forall_mem_map]
theorem sorts {H pk} {o : Many} {B : Book} {E : Bytes → Prop} (ok : ∀ σ ∈ o.2, okAt H pk o.1 σ) (b : Beats E o.2) (few : B.released.length ≤ C.opens)
    (hE : ∀ σ ∈ o.2, ptAt H pk o.1 σ ∈ B.released → E σ.ct) : Checks C H (Apart B) pk o ∨ Checks C H Twins pk o := by
  by_cases long : C.opens < o.2.length - 1
  · exact (pigeon C ok b.1 le_rfl (List.countP_le_length.trans few) (by omega)).imp_left fun c => ⟨c.1, .inl c.2⟩
  have e : cutAt C o = o.2 := List.take_of_length_le (by omega)
  have mem {σ} (h : σ ∈ o.2) : (σ, ptAt H pk o.1 σ) ∈ marksAt C H pk o := List.mem_map.2 ⟨σ, e ▸ h, rfl⟩
  rcases b.2 with ⟨σ, h, n⟩ | ⟨σ, h, σ', h', ne, c⟩
  · exact .inl ⟨e ▸ ok, .inl ⟨_, mem h, fun z => n (hE σ h z)⟩⟩
  by_cases p : ptAt H pk o.1 σ = ptAt H pk o.1 σ'
  · refine .inr ⟨e ▸ ok, _, mem h, _, mem h', p, fun z => ne ?_⟩
    have := hints_eq z (high_eq (ok σ h) (ok σ' h') p).2
    cases σ; cases σ'; simp_all
  · exact .inl ⟨e ▸ ok, .inr ⟨_, mem h, _, mem h', p, c⟩⟩
theorem enters (B : Caller) : (idealGame (one C)).chance B ≤
    (IdealSigner.idealGame (one C)).chance (wrap C Apart B) + (IdealSigner.idealGame (one C)).chance (wrap C (fun _ => Twins) B) := by
  change _ ≤ (IdealSigner.idealGame (one C)).chance (wrap (one C) Apart B) + (IdealSigner.idealGame (one C)).chance (wrap (one C) (fun _ => Twins) B)
  have hC : (one C).keys = 1 := rfl
  generalize one C = C at hC
  rw [idealGame, IdealSigner.idealGame, chance_on, chance_on, chance_on, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine le_of_le_of_eq (Hop.lazy_le _ _ _ _ 1 0 fun g => ?_) (by rw [one_mul, add_zero])
  have F : Fits (fun x l => fixed g (IdealSigner.answer C (IdealSigner.step C) x l)) (fun _ y => g (.h y)) fun _ r => g (.a r) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  simp only [fixed_play, fixed_pure, avg_pure, one_mul, add_zero]
  rw [val_wrap C _ F, val_wrap C _ F]
  rw [← val_add]
  refine val_le_rel (Both C g) (fun o σ s h => ?_) (fun x σ s F F' h le => ?_) _ _ _ ⟨[], ⟨rfl, .inl ⟨rfl, rfl⟩⟩, nofun⟩
  swap
  · rw [fixed_map, noted, h.choose_spec.1.1]; exact avg_le_maps _ _ le fun r hr => ⟨rfl, both C g hC x h r hr⟩
  obtain ⟨l, rel'⟩ := σ
  obtain ⟨⟨w, B⟩, _⟩ := s
  obtain ⟨rel, ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩ | ⟨k, ⟨⟩, ⟨⟩, hs, hf, a⟩⟩, m⟩ := h
  · exact pure_le nofun
  obtain ⟨_ | κ, o⟩ := o
  swap; · exact pure_le nofun
  rcases hl : k.live with _ | x
  · simp only [idealWins, List.getElem?_cons_zero, Option.bind_some, hl]; exact pure_le nofun
  rw [fixed_idealWins (o := (0, o)) (σ := ([k], rel')) hl]
  refine pure_le fun e => ?_
  obtain ⟨ok, bt⟩ := of_decide_eq_true e
  have won (E) (c : Checks C (fun y => g (.h y)) (E B) x.1 o) : 1 ≤ fixed g (verdict (guess ⟨some k.cls, omega0 k, some x⟩
      (decide (Tests C E (fun y => g (.h y)) (0, o) (⟨some k.cls, omega0 k, some x⟩, B)))) [k]) true := by
    rw [OneKey.fixed_verdict, if_pos]
    rw [decide_eq_true (show Tests C E _ (0, o) _ from ⟨rfl, x, rfl, c⟩)]
    exact ⟨_, List.mem_singleton_self _, k, rfl, x, hl, Classical.epsilon_spec ⟨k.s, hf x hl⟩⟩
  obtain ⟨S, D, sub, cs, cd, -⟩ := a.count
  have few : B.released.length ≤ C.opens := by
    rw [← List.length_map (fun x : Bytes => (0, x.take 64)), show _ = rel from a.same]
    exact cd.trans ((Finset.card_le_card sub).trans (cs.trans a.cap))
  rcases sorts C ok bt few fun σ h z => by
    have := (m k rfl).released _ z
    rwa [ptAt, List.take_left' (Shared.Gauss.Core.length_muOf ..), ← (ok σ h).1.2] at this with c | c
  exacts [(won Apart c).trans le_self_add, (won (fun _ => Twins) c).trans le_add_self]
end MoulinMajority.Strong.Marks
