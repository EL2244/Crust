import Rime.Proof.Sessions.DrawBase
import Rime.Turns.Proof.Plain.Step
/-! # Rime in turns: the layer plain keeps the weak and the released win -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {form : Form} {q : Bool} {α : Type} {tl : Tl ρ W T form q} {t : Lo ρ W} {ts : Si ρ W T}
  {C' : PieceSet (setting ρ W)}
theorem Still.up {d d' : DS ρ W} (h : Still d d') (L : Place ρ → Link ρ W T) (log) : d'.up form q L log = d.up form q L log := by rw [h]; rfl
theorem exists_honest (few : #W.C < ρ.t) (Wk : Workers ρ W) : ∃ j ∈ Wk.1, j ∉ W.C := by
  by_contra n
  push Not at n
  exact absurd (card_le_card (show Wk.1 ⊆ W.C from n)) (by rw [Wk.2]; exact not_le.2 few)
theorem relay_idle {gate step} {a : Above ρ W T} {i} (n : a.group = none ∨ a.keys i = none ∨ a.early ≠ none) (l free x) :
    relay (quorum := q) form C' gate step (.request i l free x) a = pure ((none, []), a) := by
  rw [relay]
  split
  · next e₁ e₂ e₃ => rcases n with n | n | n; exacts [(by rw [n] at e₁; cases e₁), (by rw [n] at e₂; cases e₂), (n e₃).elim]
  · rfl
theorem relay_request {gate step} {a : Above ρ W T} {g i k} (e₁ : a.group = some g) (e₂ : a.keys i = some k) (e₃ : a.early = none) (l free x) :
    relay (quorum := q) form C' gate step (.request i l free x) a = (fun r => (r.1, r.2.logged i r.1.2 a)) <$> step g i l free k a x := by
  rw [relay, e₁, e₂, e₃]; rfl
def plainRel (t : Lo ρ W) (ts : Si ρ W T) (s : Dealt.State (Tq ρ W T form false) × Sh ρ W T) (u : Rs ρ W T) : Prop :=
  ∃ L, s.1 = u.1.2.up form false L u.1.1.log ∧ Base t ts L u.1.1 u.1.2 ∧ u.1.1.waiting = [] ∧ u.1.1.early = none
abbrev plainHost (form : Form) (C' : PieceSet (setting ρ W)) := relay (T := T) (quorum := false) form C' (fun _ x => side (.gate x)) (plainStep form)
theorem plain_host {tl : Tl ρ W T form false} (P : Pulled tl t ts) (x s u) (r : plainRel t ts s u) :
    Cpl ((fixed tl (Dealt.answer C' x s.1)).map fun r => (r.1, r.2, s.2)) (hostR C' t ts (plainHost form C') x u)
      fun y y' => y'.1 = y.1 ∧ plainRel t ts y.2 y'.2 := by
  obtain ⟨s, S₀⟩ := s; obtain ⟨⟨a, d⟩, S⟩ := u; obtain ⟨L, rfl, h, hw, he⟩ := r
  have read {x : Dealt.Call (Tq ρ W T form false)} {v : x.Reply} {p : U ρ W T x.Reply} (e : fixed tl (Dealt.answer C' x (d.up form false L a.log)) =
      .pure (v, d.up form false L a.log)) (e' : plainHost form C' x a = (·, a) <$> p) (e'' : lawWith (semR C' t ts) p (d, S) = .pure (v, d, S)) :
      Cpl ((fixed tl (Dealt.answer C' x (d.up form false L a.log))).map fun r => (r.1, r.2, S₀)) (hostR C' t ts (plainHost form C') x ((a, d), S))
        fun y y' => y'.1 = y.1 ∧ plainRel t ts y.2 y'.2 := by
    rw [e, hostR, e', law_then_map e'', PMF.pure_map, PMF.pure_map]
    exact Cpl.pure ⟨rfl, L, rfl, h, hw, he⟩
  have setup (y : Setup ρ W) : Cpl ((fixed tl (Dealt.answer C' (y.call _) (d.up form false L a.log))).map fun r => (r.1, r.2, S₀))
      (hostR C' t ts (plainHost form C') (y.call _) ((a, d), S)) fun y y' => y'.1 = y.1 ∧ plainRel t ts y.2 y'.2 := by
    rw [y.left (t := t), hostR, y.right, PMF.map_comp, PMF.map_comp]
    refine Cpl.maps _ fun r hr => ?_
    obtain ⟨e₁, -, -, e₄, -, e₆⟩ := y.still (C' := C') (a := a) r.1
    exact ⟨rfl, L, by simp only [comp, e₁], h.setup y r hr, e₄.trans hw, e₆.trans he⟩
  rcases x with (x | ⟨gid, mu⟩ | x) | y | _ | img | ⟨i, E, k⟩ | ⟨gid, vs⟩ | ⟨i, l, free, x⟩
  · exact read (congrArg (fun v => PMF.pure (v, _)) (P.s x)) rfl (run_s _)
  · exact read (congrArg (fun v => PMF.pure (v, _)) (P.ap ..)) rfl (run_ap ..)
  · exact read (congrArg (fun v => PMF.pure (v, _)) (P.gate x)) rfl (run_gate _)
  · exact read (congrArg (fun v => PMF.pure (v, _)) (P.f y)) rfl (run_hash _)
  · exact setup .tries
  · exact setup (.deal img)
  · exact setup (.load i E k)
  · exact setup (.name gid vs)
  rcases hg : d.group with _ | g
  · exact read (p := pure _) (by rw [Dealt.answer, show (d.up form false L a.log).group = none from hg]; rfl)
      (relay_idle (.inl (h.group.trans hg)) ..) rfl
  rcases hs : d.shares i with _ | ⟨E, k⟩
  · exact read (p := pure _) (by rw [Dealt.answer, show (d.up form false L a.log).group = _ from hg,
      show (d.up form false L a.log).shares i = none from hs]; rfl) (relay_idle (.inr (.inl (by rw [h.keys, hs]; rfl))) ..) rfl
  rw [Dealt.answer, show (d.up form false L a.log).group = _ from hg, show (d.up form false L a.log).shares i = _ from hs, hostR,
    plainHost, relay_request (h.group.trans hg) (by rw [h.keys, hs]; rfl) he, lawWith_map, PMF.map_comp]
  dsimp only
  rw [fixed_map, PMF.map_comp, fixed_via_eval _ (noDraw_serves k i)]
  refine (plain_step (C' := C') (S := S) (l := l) P h hw hg hs free x).map fun r y ⟨e, B, st, w, z⟩ => ?_
  obtain ⟨⟨y₁, a'⟩, d', S'⟩ := y
  cases e
  exact ⟨rfl, _, Eq.trans (by simp only [comp, DS.up, hg]; rfl) (st.up _ _).symm, B, w.trans hw, z.trans he⟩
theorem ite_le {p p' : Prop} {_ : Decidable p} {_ : Decidable p'} (h : p → p') : (if p then 1 else 0 : ℝ≥0∞) ≤ if p' then 1 else 0 := by
  split_ifs with a b <;> first | exact le_rfl | exact zero_le | exact (b (h a)).elim
theorem plain_last {tl : Tl ρ W T form false} (P : Pulled tl t ts) (few : #W.C < ρ.t) (weak : Bool) (o s u) (r : plainRel t ts s u) :
    fixed tl (finish _ (if weak then .weak else .released) o s.1) true ≤
      finR t (fun o _ => o) (finish _ (if weak then .weak else .released)) o u := by
  obtain ⟨s, S₀⟩ := s; obtain ⟨⟨a, d⟩, S⟩ := u; obtain ⟨L, rfl, h, -⟩ := r
  rw [finR, finish, finish, show (d.up form false L a.log).lost = d.lost from rfl, show (d.up form false L a.log).group = d.group from rfl]
  by_cases lost : d.lost
  · rw [if_pos lost, if_pos lost]; exact le_rfl
  rw [if_neg lost, if_neg lost]
  rcases d.group with _ | g
  · exact le_rfl
  simp only [Option.elim]
  rw [fixed_verdict _ fun _ => noDraw_call _, fixed_verdict _ fun _ => noDraw_call _,
    show (fun y => eval tl (call (Dealt.Ora.f y))) = fun y => eval t (call (Dealt.Ora.f y)) from funext P.f, PMF.pure_apply, PMF.pure_apply]
  refine ite_le fun c => ?_
  · simp only [Bool.true_eq, decide_eq_true_eq] at c ⊢
    obtain ⟨c, x, hx, win⟩ := c
    refine ⟨c, x, hx, ?_⟩
    cases weak
    · rintro ⟨Wk, ct, k, ⟨j, b⟩, all⟩
      obtain ⟨j₀, m, hj⟩ := exists_honest few Wk
      obtain ⟨pts, p, p'⟩ := all j₀ m hj
      exact win ⟨Wk, ct, k, h.low _ _ _ p _ p', ⟨j, h.sub _ b⟩, fun j m hj => (all j m hj).imp fun _ z => ⟨h.sub _ z.1, z.2⟩⟩
    · exact fun i Q ct m => win i Q ct (h.sub _ m)

abbrev Jp (ρ : Row) (W : World ρ.n) (T : ℕ) (form : Form) : Dealt.Ora (Tq ρ W T form false) ⊕ Low ρ W → Type := Two Dealt.Ora.Ans Dealt.Ora.Ans
def placeP (form : Form) : Side ρ W T ⊕ Low ρ W → (Dealt.Ora (Tq ρ W T form false) ⊕ Low ρ W) ⊕ Gate ρ W T
  | .inl (.ap gid mu) => .inl (.inl (.s (.approval gid mu))) | .inl (.gate x) => .inl (.inl (.s (.gate x))) | .inl (.shade x) => .inr x
  | .inl (.key p i ap) => .inl (.inl (.pair (min p i) (max p i) (.tag (4 + number (G := setting ρ W) p) ap)))
  | .inr (.s x) => .inl (.inl (.s (.base x))) | .inr (.f y) => .inl (.inl (.f y)) | .inr (.own i u) => .inl (.inl (.own i u))
  | .inr (.pair i j u) => if isTag (W := W) (.pair j u) then .inl (.inr (.pair i j u)) else .inl (.inl (.pair i j u))
def backP (form : Form) : (z : Side ρ W T ⊕ Low ρ W) → Two (Jp ρ W T form) (fun _ => Seed) (placeP form z) → Two Side.Ans Dealt.Ora.Ans z
  | .inl (.key ..), v => B.take 32 (v : B 80)
  | .inl (.ap ..), v | .inl (.gate _), v | .inl (.shade _), v | .inr (.s _), v | .inr (.f _), v | .inr (.own ..), v
  | .inr (.pair _ _ (.id ..)), v | .inr (.pair _ _ (.nonce _)), v | .inr (.pair _ _ (.mask ..)), v | .inr (.pair _ _ (.sd _)), v
  | .inr (.pair _ _ (.rnd _)), v | .inr (.pair _ _ (.coins _)), v | .inr (.pair _ _ (.piece _)), v | .inr (.pair _ _ (.seeds _)), v
  | .inr (.pair _ _ (.dither _)), v | .inr (.pair _ _ (.tag ..)), v => v
def unP (form : Form) : (Dealt.Ora (Tq ρ W T form false) ⊕ Low ρ W) ⊕ Gate ρ W T → Option (Side ρ W T ⊕ Low ρ W)
  | .inr x => some (.inl (.shade x)) | .inl (.inr z) => some (.inr z)
  | .inl (.inl (.s (.approval gid mu))) => some (.inl (.ap gid mu)) | .inl (.inl (.s (.gate x))) => some (.inl (.gate x))
  | .inl (.inl (.s (.base x))) => some (.inr (.s x)) | .inl (.inl (.f y)) => some (.inr (.f y)) | .inl (.inl (.own i u)) => some (.inr (.own i u))
  | .inl (.inl (.pair a b (.tag c ap))) => if h : c - 5 < ρ.n then some (.inl (.key ⟨c - 5, h⟩ (if ⟨c - 5, h⟩ = a then b else a) ap)) else none
  | .inl (.inl (.pair a b u)) => some (.inr (.pair a b u))
theorem placeP_injective : Injective (placeP (ρ := ρ) (W := W) (T := T) form) := by
  refine Injective.of_comp (f := unP form) (show Injective (fun z => unP form (placeP form z)) from ?_)
  rw [show (fun z => unP (ρ := ρ) (W := W) (T := T) form (placeP form z)) = some from funext fun z => ?_]
  · exact Option.some_injective _
  rcases z with (_ | _ | _ | ⟨p, i, ap⟩) | (_ | _ | _ | ⟨_, _, u⟩) <;> try rfl
  · have e : 4 + number (G := setting ρ W) p - 5 = p := by unfold number; omega
    simp only [placeP, unP, e, p.2, dif_pos, Fin.eta]
    rcases le_total p i with x | x
    · simp [x]
    · by_cases c : p = i <;> simp [x, c]
  · cases u <;> rfl
theorem law_take : (unif (B 80)).map (B.take 32) = unif Key := by
  rw [← Share.Draw.unif_restrict (e := Fin.castLE (show 32 ≤ 80 by decide)) (Fin.castLE_injective _)]
  congr 1; funext v i
  simp only [B.take, B.slice, comp, zero_add]; rw [dif_pos (by omega)]; rfl
theorem direct : Direct := fun ρ W T form C' _ few weak B => by
  rw [dealt_on, dealt_on, show plain form C' = layerOf (plainHost form C') (fun o _ => o) from rfl, chance_right, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  let ν := laws (laws (Dealt.Ora.law (T := Tq ρ W T form false)) (Dealt.Ora.law (T := Masked.signer ρ W))) fun _ : Gate ρ W T => unif Seed
  rw [← tables.1 _ _ _ Dealt.Ora.Ans _ Dealt.Ora.law ν (fun z => .inl (.inl z)) (fun _ v => v) _ (fun _ _ e => by simpa using e) fun _ => PMF.map_id _,
    ← tables.1 _ _ _ _ _ (laws Side.law Dealt.Ora.law) ν (placeP form) (backP form) _ placeP_injective fun z => by
      rcases z with (_ | _ | _ | _) | (_ | _ | _ | ⟨_, _, u⟩) <;> first | exact PMF.map_id _ | exact law_take | (cases u <;> exact PMF.map_id _)]
  have (j : Dealt.Ora (Tq ρ W T form false) ⊕ Low ρ W) : Countable (Jp ρ W T form j) := by
    rcases j with z | z <;> exact inferInstanceAs (Countable z.Ans)
  refine half_le _ fun tj => ?_
  let tl : Tl ρ W T form false := fun z => tj (.inl z)
  let t : Lo ρ W := fun
    | .s x => tl (.s (.base x)) | .f y => tl (.f y) | .own i u => tl (.own i u)
    | .pair i j u => if isTag (W := W) (.pair j u) then tj (.inr (.pair i j u)) else tl (.pair i j u)
  let ts : Si ρ W T := fun
    | .ap gid mu => tl (.s (.approval gid mu)) | .gate x => tl (.s (.gate x)) | .shade _ => (0 : Seed)
    | .key p i ap => Rime.B.take 32 (tl (.pair (min p i) (max p i) (.tag (4 + number (G := setting ρ W) p) ap)) : Rime.B 80)
  have P : Pulled tl t ts := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ h => (if_neg h).symm, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  have eR : (fun z S => lawWith (half tj) (backP form z <$> call (placeP form z)) S) = semZ t ts := by
    funext z S
    rw [lawWith_map, lawWith_call]
    rcases z with (_ | _ | _ | _) | (_ | _ | _ | ⟨_, _, u⟩) <;> first | exact PMF.pure_map .. | exact PMF.map_id _ | (cases u <;> exact PMF.pure_map ..)
  have eL : (fun z S => lawWith (half (X := Gate ρ W T) (Y := Seed) tj) ((fun v => v) <$> call (Sum.inl (Sum.inl z))) S) = fun z S => PMF.pure (tl z, S) := by
    funext z S; rw [lawWith_map, lawWith_call]; exact PMF.pure_map ..
  have still {β : Type} (p : Prog _ _ β) (S : Sh ρ W T) : lawWith (fun z S => PMF.pure (tl z, S)) p S = (fixed tl p).map (·, S) := by
    rw [← law_still (h := fun z S => PMF.pure (tl z, S)) (r := call) (fun _ => lawWith_call ..), via_self]
  rw [lawWith_via, lawWith_via, eR, eL, avg_right, avg_play]
  refine le_of_eq_of_le ((Share.avg_bind' ..).trans (congrArg _ (funext fun rho => (Share.avg_bind' ..).trans (congrArg _ (funext fun A =>
    (Share.avg_bind' ..).trans (congrArg _ (funext fun ks => avg_pure ..))))))) (opening_le fun rho A ks => ?_)
  refine val_le_rel (plainRel t ts) (fun o s u r => ?_) (fun x s u F F' r le => ?_) _ _ _ ⟨_, rfl, base_first t ts rho A ks, rfl, rfl⟩
  · rw [still, avg_map]; exact (avg_true _).le.trans (plain_last P few weak o s u r)
  · rw [Common.under, still, PMF.map_comp]
    exact plain_host P x s u r F F' fun y y' j => by obtain ⟨_, _⟩ := y'; cases j.1; exact le _ _ _ j.2
end Rime.Turns
