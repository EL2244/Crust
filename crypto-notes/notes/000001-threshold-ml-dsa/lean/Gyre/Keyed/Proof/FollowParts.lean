import Gyre.Keyed.Proof.FollowGive
/-! # Parts: pads of game 4 are those of the ideal game -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Engine.State p} {α : Type}
/-- From the state `s` the code can only end with a result in `P`, in the same state. -/
def Still (ρ : Reader z (Shadow p π)) (s : Shadow p π) (c : Code p π α) (P : α → Prop) : Prop := ∀ b u, ρ.Runs c s b u → P b ∧ u = s
section
variable {ρ : Reader z (Shadow p π)} {β : Type}
theorem Still.pure {P : α → Prop} {a : α} (h : P a) : Still ρ s (pure a) P := fun _ _ r => ⟨r.pure.1 ▸ h, r.pure.2⟩
theorem Still.bind {c : Code p π α} {f : α → Code p π β} {P Q} (h : Still ρ s c P) (hf : ∀ a, P a → Still ρ s (f a) Q) : Still ρ s (c >>= f) Q :=
  fun _ _ r => by obtain ⟨x, v, r1, r2⟩ := r.bind; obtain ⟨a, rfl⟩ := h _ _ r1; exact hf _ a _ _ r2
theorem Still.foldlM {Z : Type} {V : Z → Type} {e : (z : Z) → V z} {f : List α → β → Code p π (List α)} {f' : ℕ → α → β → Prog Z V α} {n : ℕ} (l : List β)
    (h : ∀ a : List α, a.length = n → ∀ b ∈ l, Still ρ s (f a b) (· = a.mapIdx fun c y => ev e (f' c y b))) (a : List α) (ha : a.length = n) :
    Still ρ s (l.foldlM f a) (· = a.mapIdx fun c y => ev e (l.foldlM (f' c) y)) := by
  induction l generalizing a with
  | nil => exact .pure (List.ext_getElem (by simp) fun _ _ _ => by simp)
  | cons b l ih =>
    rw [List.foldlM_cons]
    refine (h a ha b (.head _)).bind ?_
    rintro _ rfl
    simpa only [List.mapIdx_mapIdx, List.foldlM_cons, ev_bind, Function.comp_def] using
      ih (fun a ha b hb => h a ha b (.tail _ hb)) (a.mapIdx fun c y => ev e (f' c y b)) (by simpa using ha)
theorem Still.mapM {f : β → Code p π α} {φ : β → α} (l : List β) (h : ∀ b ∈ l, Still ρ s (f b) (· = φ b)) : Still ρ s (l.mapM f) (· = l.map φ) := by
  induction l with
  | nil => simp only [List.mapM_nil]; exact .pure rfl
  | cons b l ih =>
    simp only [List.mapM_cons]
    exact (h b (.head _)).bind fun _ e => (ih fun b hb => h b (.tail _ hb)).bind fun _ e' => .pure (by rw [e, e']; rfl)
end
theorem ev_mapM {Z β : Type} {V : Z → Type} (e : (z : Z) → V z) (f : β → Prog Z V α) (l : List β) : ev e (l.mapM f) = l.map fun b => ev e (f b) := by
  induction l with
  | nil => simp only [List.mapM_nil]; rfl
  | cons b l ih => simp only [List.mapM_cons, ev_bind, ih]; rfl
theorem start_mono (n m : ℕ) {a b : ℕ} (h : a ≤ b) : start n m a ≤ start n m b := Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
theorem start_end (n : ℕ) {m : ℕ} (h : 0 < m) : start n m m = n := Nat.mul_div_cancel_left n h
theorem blocks {v : List Fq} {m : ℕ} (hm : 0 < m) {φ : ℕ → List Fq} {ψ : ℕ → Fq} (h : ∀ b < m,
    φ b = ((v.take (start v.length m (b + 1))).drop (start v.length m b)).mapIdx fun c _ => ψ (start v.length m b + c)) :
    ((List.range m).map φ).flatten = (List.range v.length).map ψ := by
  have key : ∀ k ≤ m, ((List.range k).map φ).flatten = (List.range (start v.length m k)).map ψ := fun k hk => by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have a := start_mono v.length m k.le_succ
      have b := (start_mono v.length m hk).trans_eq (start_end _ hm)
      rw [List.range_succ, List.map_append, List.flatten_append, ih (by omega), ← Nat.add_sub_cancel' a, List.range_add, List.map_append]
      congr 1; simp only [List.map_singleton, List.flatten_singleton, h k hk]
      exact List.ext_getElem (by simp; omega) fun _ _ _ => by simp
  rw [key m le_rfl, start_end _ hm]
theorem find_block {n m b c : ℕ} (hb : b < m) (h1 : start n m b ≤ c) (h2 : c < start n m (b + 1)) :
    ((List.range m).find? fun b => c < start n m (b + 1)) = some b :=
  List.find?_range_eq_some.2 ⟨by simpa, by simpa, fun j hj => by have := start_mono n m (show j + 1 ≤ b from hj); simp; omega⟩
theorem still_ask {wd} {x : In p π} {P} (h : Tri g (fun _ => True) (trueRead z wd ω x) s fun a u => P a ∧ u = s) : Still (reader g z wd ω) s (ask x) P :=
  fun b u r => by unfold Reader.Runs ask at r; rw [lawWith_call] at r; exact fixed_support h _ r
theorem still_half {wd k sid i l} : Still (reader g z wd ω) s (ask (.half k sid i l))
    (· = if ∃ y ∈ s.dealer sid i, y.2.1 l = k then gPriv g (.half k sid i l) else gPub g (.half k sid i l)) :=
  still_ask ((Tri.keyed True (.half k sid i l) k sid i l fun _ => id).imp fun _ _ m => m.elim
    (fun ⟨y, a, b, _, c, d⟩ => ⟨d.trans (if_pos ⟨y, a, b⟩).symm, c⟩) fun ⟨a, b, c⟩ => ⟨b.trans (if_neg fun ⟨y, d, e⟩ => a ⟨y, d, e, .inl trivial⟩).symm, c⟩)
theorem width_eq (G : Γ.Good) {st : State p π} {x : Proc p π} {M V} (hM : x.members = some M) (hV : x.script = some V) :
    widthOf Γ H E (x.job, M.1) V = match (place Γ H E st x).1 with | .sum v _ => v.length | _ => 0 := by
  have k s1 τ := skeleton_eq (S := Fq) G H E (x.job.task, M.1) V.D (fun _ => none) s1 τ V.rest
  have k' s1 τ s1' τ' := (Prod.ext_iff.1 ((k s1 τ).symm.trans (k s1' τ'))).1
  unfold widthOf place; rw [hM, hV]; simp only [program_eq]
  have := k' 0 0 (match x.job with | .sign name .. => (st.stored x.party name).getD 0 | _ => 0) (tape V.D x.points)
  dsimp only at this
  generalize (Plan.run _ V.rest).1 = c at this ⊢; generalize (Plan.run _ V.rest).1 = c' at this ⊢
  cases c <;> cases c' <;> first | rfl | (simp only [Plan.map, reduceCtorEq] at this; done) | skip
  simpa [Plan.map, Plan.front] using congrArg (fun c : Plan PUnit => c.front.2.1.length) this
variable (G : Γ.Good) (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω enc s s' t) (nb : ¬ s.Bad)
include T in
theorem still_part {n x v M a W V} (h : At g ω Γ H E s s' t n x v M a W) (hV : x.script = some V) {A : Finset (Party p)} (hA : A ⊆ V.D) {k} (hk : k < #V.D)
    {y : List Fq} {first} (hf : first = start (widthOf Γ H E (x.job, M.1) V) #V.D) (hy : first k + y.length ≤ first (k + 1)) (hs : y.length ≤ 2 ^ 24) :
    Still (reader g z (widthOf Γ H E) ω) s (part x (x.job, M.1) V A k y)
      (· = y.mapIdx fun c u => ev (askG g) (Engine.part (a, M.1) W A x.party (first k + c) u)) := by
  subst hf
  suffices H : Still _ s (part x (x.job, M.1) V A k y) (· = (y.map (weight A x.party * ·)).mapIdx fun c u => ev (askG g) (List.foldlM _ u _)) from
    fun b u r => ⟨(H b u r).1.trans (List.ext_getElem (by simp) fun _ _ _ => by simp only [List.getElem_mapIdx, List.getElem_map]; rfl), (H b u r).2⟩
  refine Still.foldlM (n := y.length) _ (fun b hb i hi => ?_) _ (by simp)
  obtain ⟨ne, hi⟩ := mem_erase.1 (mem_toList.1 hi)
  obtain ⟨hv, hj, h', hW, r⟩ := h.mirror.script V hV M h.members
  have f := T.good.procs n x h.left
  have me : s.dealer (x.job, M.1) x.party = some (n, x.out, x.own) :=
    shadow_dealer.2 ⟨(n, x), State.dealer_iff.2 ⟨(f.dealt M h.members).1, h.left, rfl, rfl, by rw [h.members]; rfl⟩, rfl⟩
  refine still_half.bind fun _ e1 => still_half.bind fun _ e2 => .bind
    (still_ask (P := Padded g (widthOf Γ H E) (a, M.1) W (x.job, M.1) V A k (min i x.party) (max i x.party)) ?_) fun r hr => .pure ?_
  swap
  · refine List.ext_getElem (by simp) fun c h1 _ => ?_
    have h2 : c < y.length := by simpa [hb] using h1
    have := hr ⟨c, by omega⟩ ⟨by dsimp only; omega, hk⟩
    simp only [List.getElem_mapIdx, ev_map, nth, show c < 2 ^ 25 by omega, dif_pos, this]; rfl
  subst e1 e2
  have ne' : min i x.party ≠ max i x.party := by rcases le_total i x.party with c | c <;> simp [c, ne, ne.symm]
  unfold trueRead; dsimp only; split
  swap
  · exact (Tri.pairPad T.listed _ _ _ _ _ _ _ fun _ _ _ _ _ => .inl (.inr trivial)).imp fun _ _ m => (m.2 _ _ h.sid hv).symm
  rename_i c
  have ci : i ∈ p.C := by
    rcases le_total i x.party with d | d <;> simp only [d, min_eq_left, max_eq_right, min_eq_right, max_eq_left] at c <;>
      simpa [f.honest] using c
  obtain ⟨-, hd, hh, en⟩ := r i (hA hi); obtain ⟨e, he, ek⟩ := en ci
  obtain ⟨-, hd', hh', -⟩ := r _ hj
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 ((f.script V hV i (hA hi)).resolve_right ne)
  obtain ⟨-, o, ho, -⟩ := f.dealt M h.members
  have kn := (h.mirror.dealt M h.members o ho).2.2.2.2.1 i ci
  have h1 : Tri.trHalf g s (x.job, M.1) V x.party i = some (gPriv g (.half (x.out i) (x.job, M.1) x.party i)) := by
    simp [Tri.trHalf, Option.mem_def.1 hh', f.honest, me, Option.filter, kn]
  have h2 : Tri.trHalf g s (x.job, M.1) V i x.party = some (gPub g (.half k' (x.job, M.1) i x.party)) := by
    simp [Tri.trHalf, Option.mem_def.1 hh, ci, Option.mem_def.1 he, ek, hk']
  have K : Shows (fun _ => True) s := T.shows.congr rfl (.refl s) rfl fun _ _ => trivial
  rw [if_pos ⟨_, me, rfl⟩, if_neg fun ⟨y, hy, _⟩ => (T.shows _ _ y hy).1 ci, hk', Option.getD_some]
  refine (Tri.readPad T.listed K True _ _ _ _ _ _ _).imp fun _ _ m => ?_
  rcases le_total i x.party with d | d <;> simp only [d, min_eq_left, max_eq_right, min_eq_right, max_eq_left] at m ne' c ⊢
  · exact (m.2 ne' c _ _ _ _ h.sid hv h2 h1 (add_comm _ _)).symm
  · exact (m.2 ne' c _ _ _ _ h.sid hv h1 h2 rfl).symm
include G T nb
theorem step_parts (n A) : Couples g z keys ω enc Γ H E s s' t (.parts n A) := by
  have sv : sieved s (.parts n A) = .parts n A := sieved_eq (by simp) (by simp) (by simp)
  have main {o} (st : Still (reader g z (widthOf Γ H E) ω) s (drive enc Γ H E (.parts n A) s.state) (· = ({ values := o }, s.state))) :
      Coupled (Goal g z (widthOf Γ H E) ω enc) 1 0 (lft g (hostSim z keys ω enc Γ H E (.inr (.parts n A))) s) (.pure (({ values := o } : Sent p π), s', t)) := by
    rw [host_other (by simp [Move.kind])]; unfold driveSim
    rw [lft_get, show ahead (.parts n A) = pure () from rfl, pure_bind, lft_bind, sv, lft_trueRun]
    refine fun F F' _ hF => ?_
    rw [one_mul, add_zero, mean_pure, mean_bind]
    refine mean_le _ fun r hr => ?_
    obtain rfl : r = (({ values := o }, s.state), s) := Prod.ext (st _ _ hr).1 (st _ _ hr).2
    dsimp only; rw [lft_modify, if_neg (by simp), lft_pure, mean_pure]
    exact hF _ _ (.inr ⟨rfl, T⟩)
  have idle (e : drive enc Γ H E (.parts n A) s.state = pure ({}, s.state)) := main (o := []) (by rw [e]; exact .pure rfl)
  unfold Couples mimic; rw [rgt_get]
  refine at_cases (mv := .parts n A) (H := H) (E := E) G T nb trivial (fun a _ c => ?_) fun x v M a W h eL _ => ?_
  · rw [sv] at a
    cases hx : s.state.procs[n]? with
    | none => rw [T.none' hx]; exact idle a
    | some x =>
      obtain ⟨v, hv⟩ := T.proc' hx
      simp only [Move.proc, hx, Option.bind_some] at c
      rw [hv]; dsimp only; rw [c]; exact idle a
  have hr := h.right; simp only [Move.proc] at hr; rw [hr]
  have nd := h.node; have hi := h.ideal; have hM := h.members; simp only [Move.proc] at hi
  rw [sv] at eL; unfold step at eL
  have sp := fun V hV A hA => @still_part p π g z ω enc Γ H E s s' t T _ x v M a W V h hV A hA
  have sc := fun V hV => h.mirror.script V hV M h.members
  have wd := fun V => width_eq (H := H) (E := E) (st := s.state) (V := V) G hM
  generalize place Γ H E s.state x = c at *
  obtain ⟨c, lk⟩ := c
  obtain ⟨j, job, spr, mem, out, cn, own, mn, ob, ks, pts, scr, hl, sd⟩ := x
  dsimp only at hM; subst hM
  cases scr with
  | none => cases hl <;> exact idle eL
  | some V =>
    obtain ⟨-, hj, h', rfl, -⟩ := sc V rfl
    have wv := wd V rfl
    clear wd
    dsimp only at wv ⊢
    have quiet (e : drive enc Γ H E (.parts n A) s.state = pure ({}, s.state)) (io : ∀ B, idealOn g ω Γ H E (.parts n B) t = ([], t)) {P : Prop} [Decidable P] {B} :
        Coupled (Goal g z (widthOf Γ H E) ω enc) 1 0 (lft g (hostSim z keys ω enc Γ H E (.inr (.parts n A))) s)
          (rgt g ω Γ H E (if P then (fun o => ({ values := o } : Sent p π)) <$> ideal (.parts n B) else pure {}) (s', t)) := by
      split
      · rw [rgt_map, rgt_ideal, PMF.pure_map, io]; exact idle e
      · exact idle e
    cases hl
    swap
    · exact quiet eL fun B => by simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, hi, Option.elim, Engine.step, nd, if_true, ev_pure]
    rcases c with ⟨w, k⟩ | _ | _ | _ | _ | _ | _ | _ | _
    case sum =>
      dsimp only at eL wv; rw [wv]
      split <;> rename_i d
      swap
      · rw [if_neg d] at eL; exact idle eL
      rw [if_pos d] at eL
      have pos : 0 < #V.D := card_pos.2 ⟨_, hj⟩
      rw [rgt_map, rgt_ideal, PMF.pure_map]
      simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, hi, Option.elim, Engine.step, nd, Bool.false_eq_true, if_false]
      rw [if_pos fun c _ B hB => by
        obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 hB
        exact d.2 b (List.mem_range.1 (List.mem_of_find?_eq_some hb)) B e, ev_map, ev_mapM]
      refine main ?_
      rw [eL, map_eq_pure_bind]
      refine (Still.mapM _ fun b hb => ?_).bind fun _ e => .pure (by rw [e, blocks pos fun _ _ => rfl])
      have hb := List.mem_range.1 hb
      have le := (start_mono w.length #V.D (show b + 1 ≤ #V.D from hb)).trans_eq (start_end _ pos)
      have mo : start w.length #V.D b ≤ start w.length #V.D (b + 1) := start_mono _ _ b.le_succ
      have ext {φ ψ : ℕ → Fq → Fq} (H : ∀ c, start w.length #V.D b + c < start w.length #V.D (b + 1) → φ c (w.getD (start w.length #V.D b + c) 0) = ψ c 0) :
          ((w.take (start w.length #V.D (b + 1))).drop (start w.length #V.D b)).mapIdx φ =
            ((w.take (start w.length #V.D (b + 1))).drop (start w.length #V.D b)).mapIdx fun c _ => ψ c 0 :=
        List.ext_getElem (by simp) fun c h1 _ => by
          have : start w.length #V.D b + c < start w.length #V.D (b + 1) := by simp at h1; omega
          simp only [List.getElem_mapIdx, List.getElem_drop, List.getElem_take, ← H c this]
          rw [List.getD_eq_getElem _ _ (by omega)]
      have zero (a : List Fq) : a.map (fun _ => (0 : Fq)) = a.mapIdx fun _ _ => 0 := List.ext_getElem (by simp) fun _ _ _ => by simp
      cases e : A b with
      | none => exact .pure ((zero _).trans (ext (ψ := fun c _ => _) fun c hc => by rw [find_block hb (by omega) hc, Option.bind_some, e]; rfl))
      | some B =>
        dsimp only; split <;> rename_i cj
        · refine fun y u r => ⟨?_, (sp V rfl B (d.2 b hb B e).1 hb (first := start w.length #V.D) (by rw [wv]) (by simp; omega) (by simp; omega) y u r).2⟩
          exact (sp V rfl B (d.2 b hb B e).1 hb (first := start w.length #V.D) (by rw [wv]) (by simp; omega) (by simp; omega) y u r).1.trans
            (ext (ψ := fun c _ => _) fun c hc => by rw [find_block hb (by omega) hc, Option.bind_some, e]; simp only [if_pos cj])
        · exact .pure ((zero _).trans (ext (ψ := fun c _ => _) fun c hc => by
            rw [find_block hb (by omega) hc, Option.bind_some, e]; simp only [if_neg cj]; rfl))
    all_goals exact quiet eL fun B => by simp only [idealOn, moveOn, Engine.answer, Engine.Move.proc, hi, Option.elim, Engine.step, nd]; rfl
end Gyre.Keyed
