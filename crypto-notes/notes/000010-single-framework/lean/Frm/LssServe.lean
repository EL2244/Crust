import Frm.LssServeRead
import Frm.LssLive
import Frm.QuoLss
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Arr
variable {Pt R K Pb L X O A C N : Type} [CommRing K] [Mod K X] [Mod K O]

abbrev RQ (Pt A N : Type) := N ⊕ (((Nat × Pt) ⊕ A) ⊕ Unit)
abbrev RP (Pt R L X O A C N α : Type) := Prog (RQ Pt A N) (EC Pt R L X O (Option (R → X) ⊕ C)) α
/-- The tagged opening shares of honest members, and the true opening shares of corrupt members from their shares y. -/
noncomputable def Par.list (S : Par Pt R K) (cor : Pt → Bool) (T : List (Pt × Msg Pt R L X O)) (y : Nat × Pt → R → X)
    (r : Req Pt L X O) : Pt → R → O := fun j =>
  if cor j then S.ent j r fun g => y (g, j) else (lookup (T.map fun x => ((x.1, x.2.1), x.2.2)) (j, r)).getD fun _ => 0
def shown : EC Pt R L X O (Option (R → X) ⊕ C) → Option (R → X) | .inr (.inl (.inl o)) => o | _ => none
def hand (mk : Pt → N) : List Pt → RP Pt R L X O A C N Unit
  | [] => .ret ()
  | i :: l => .ask (.inl (mk i)) fun _ => hand mk l
noncomputable def relayStep (S : Par Pt R K) (cor : Pt → Bool) (mk : Pt → Req Pt L X O → List Pt → (Pt → R → O) → N) (A C : Type)
    (_ : Unit) : (Req Pt L X O × List Pt) ⊕ A → RP Pt R L X O A C N ((O ⊕ C) × Unit)
  | .inl (r, V) => .ask (.inr (.inr ())) fun a => match a with
    | .inr (.inr T) => (peeks (K := K) (fun q => .inr (.inl (.inl q))) shown (corShares cor r.G V)).bind fun y =>
        (hand (fun i => mk i r V (S.list cor T y r)) (honest cor V)).map fun _ =>
          (.inl (S.value (((honest cor V).head?.map S.com).getD 0) V (S.list cor T y r)), ())
    | _ => Prog.fail
  | .inr a => (inR (inL (inR (call a)))).map fun c => (.inr c, ())
/-- **The network that delivers**: it reads the tags and the shares of the corrupt members of V, hands the list to each honest
member of V, and returns the value of the list. -/
noncomputable def relay (S : Par Pt R K) (cor : Pt → Bool) (mk : Pt → Req Pt L X O → List Pt → (Pt → R → O) → N) (A C : Type) :
    Simu ((Req Pt L X O × List Pt) ⊕ A) (O ⊕ C) (RQ Pt A N) (EC Pt R L X O (Option (R → X) ⊕ C)) :=
  ⟨Unit, (), relayStep S cor mk A C⟩

abbrev Net (Pt R Pb L X O N : Type) :=
  (Pt → St Pt R Pb L X O) → N → Prog (LH Pt R L X O) (LB Pb R X) (Bool × (Pt → St Pt R Pb L X O))
variable {S : Par Pt R K} {B : BoxPar Pt X O} {quo : List Pt → List Pt → Prop}
/-- An honest member takes a list that passes the tests. -/
def Takes (S : Par Pt R K) (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) (net : Net Pt R Pb L X O N)
    (mk : Pt → Req Pt L X O → List Pt → (Pt → R → O) → N) (r : Req Pt L X O) : Prop :=
  ∀ ps i V e T, B.cor i = false → (r, e i) ∈ (ps i).own → Quo.Tests S quo i r V e →
    (∀ j ∈ V.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T) → ∀ (σ : Type) (st : SS σ Pt Pb (R → X)) s G,
    ((net ps (mk i r V e)).run (both st (tgH B.cor)) (s, T)).E G =
      G ((true, put ps i { ps i with got := (r, S.value (S.com i) V e) :: (ps i).got }), (s, T))

section inv
variable {ps : Pt → St Pt R Pb L X O} {c : Cache Pb X} {v sv : Vis X} {T : List (Pt × Msg Pt R L X O)} {b : BSt Pt Pb L X O}
theorem lookup_mem {α β : Type} {l : List (α × β)} {a : α} {x : β} (h : (a, x) ∈ l) : ∃ y, lookup l a = some y ∧ (a, y) ∈ l := by
  unfold lookup
  cases e : l.find? fun x => x.1 = a with
  | none => exact absurd (by simp) (List.find?_eq_none.1 e _ h)
  | some z => exact ⟨z.2, rfl, by have : z.1 = a := (by simpa using List.find?_some e); rw [← this]; exact List.mem_of_find?_eq_some e⟩
theorem Inv.list (h : Inv S B ps c v T sv b) {r : Req Pt L X O} (hr : Lin K r.G r.fn) {V : List Pt} {k : Nat} (hk : ∀ j ∈ V, S.com j = k)
    (ha : ∀ j ∈ honest B.cor V, b.Asked j r) {y : Nat × Pt → R → X}
    (hy : ∀ q ∈ corShares B.cor r.G V, y q = S.share (v.at K (q.1, S.com q.2)) (c.val B.x0 q.1) q.2) {j : Pt} (m : j ∈ V) :
    S.list B.cor T y r j = S.trueList v (c.val B.x0) k r j ∧ (B.cor j = true ∨ (j, r, S.list B.cor T y r j) ∈ T) := by
  cases x : B.cor j with
  | true =>
    refine ⟨funext fun a => ?_, .inl rfl⟩
    simp only [Par.list, x, if_true, Par.trueList, Par.ent]
    split
    · exact hr.reads _ _ fun g hg => by rw [hy (g, j) (mem_corShares.2 ⟨hg, m, x⟩), hk j m]
    · rfl
  | false =>
    have t := h.sent (ha j (List.mem_filter.2 ⟨m, by simp [x]⟩))
    obtain ⟨w, e, hw⟩ := lookup_mem (List.mem_map_of_mem (f := fun x : Pt × Msg Pt R L X O => ((x.1, x.2.1), x.2.2)) t)
    obtain ⟨⟨j', r', w'⟩, hv, e'⟩ := List.mem_map.1 hw
    cases e'
    dsimp only at e
    have : S.list B.cor T y r j = w' := by simp only [Par.list, x, Bool.false_eq_true, if_false, e, Option.getD_some]
    rw [this]
    exact ⟨by rw [← hk j m, (h.of_tag hv).2, (h.of_tag t).2], .inr hv⟩
theorem Inv.swap (h : Inv S B ps c v T sv b) {l : List (Pt × Req Pt L X O)} (e : ∀ x, x ∈ l ↔ x ∈ b.allowed) :
    Inv S B ps c v T sv { b with allowed := l } :=
  ⟨h.core, h.cache, h.log, h.tags, h.own, fun i r => by simp only [e]; exact h.got i r, fun i r m => h.asked i r ((e _).1 m)⟩
end inv

variable {net : Net Pt R Pb L X O N} {mk : Pt → Req Pt L X O → List Pt → (Pt → R → O) → N} {σ : Type}
  (st : SS σ Pt Pb (R → X)) (ad : Step σ ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C))
theorem E_hand {r} (hn : Takes S B quo net mk r) (hQ : Quo.Enough S B quo) {c v T sv V e} (s : σ)
    (ht : ∀ j ∈ V, B.cor j = true ∨ (j, r, e j) ∈ T) : ∀ (l : List Pt) {ps} {b : BSt Pt Pb L X O}, Inv S B ps c v T sv b →
    (∀ i ∈ l, B.cor i = false ∧ Quo.Tests S quo i r V e) →
    ∃ ps', Inv S B ps' c v T sv { b with allowed := l.map (·, r) ++ b.allowed } ∧ ∀ G,
      ((hand (fun i => mk i r V e) l).run (onAdv net (both st (tgH B.cor)) (both ad tgA)) (ps, (s, T))).E G = G ((), (ps', (s, T)))
  | [], ps, b, h, _ => ⟨ps, h, fun _ => E_ret _ _ _ _⟩
  | i :: l, ps, b, h, hl => by
    obtain ⟨ci, ts⟩ := hl i (List.mem_cons_self ..)
    have ti := (ht i ts.1).resolve_left (by simp [ci])
    have tg := fun j (m : j ∈ V.filter (· ≠ i)) => ht j (List.mem_filter.1 m).1
    obtain ⟨p1, p2⟩ := Quo.passes hQ h ti ts tg
    obtain ⟨ps', h', e'⟩ := E_hand hn hQ s ht l (h.take p1.1) fun j m => hl j (List.mem_cons_of_mem _ m)
    refine ⟨ps', h'.swap fun x => by simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append]; grind, fun G => ?_⟩
    rw [hand, E_ask]
    simp only [onAdv, wrap, E_map, hn ps i V e T ci ((h.own _ _).2 ti) ts tg, p2]
    exact e' G

variable {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C)} (D : Deals S B.cor B.x0 Z Y)
def Served (x : (BSt Pt Pb L X O × Nat) × Z.σ) (y : Unit × ((Pt → St Pt R Pb L X O) × (Y.σ × List (Pt × Msg Pt R L X O)))) : Prop :=
  ∃ c v sv, D.J ((c, v), x.2) y.2.2.1 ∧ Inv S B y.2.1 c v y.2.2.2 sv x.1.1
theorem serve_hon (hL : Linear K B) {ps c v T sv s y} {b : BSt Pt Pb L X O} (j : D.J ((c, v), s) y) (h : Inv S B ps c v T sv b) (q)
    (f : (BB Pb O × BSt Pt Pb L X O) × Z.σ → Rat) (f' : (BB Pb O × (Pt → St Pt R Pb L X O)) × (Y.σ × List (Pt × Msg Pt R L X O)) → Rat)
    (hf : ∀ a ps c v T s y b, D.J ((c, v), s) y → Inv S B ps c v T sv b → f ((a, b), s) ≤ f' ((a, ps), (y, T))) (h0 : ∀ r, 0 ≤ f' r) :
    ((bxH B b q).run Z.hon s).E f ≤ ((paH S B ps q).run (both Y.hon (tgH B.cor)) (y, T)).E f' := by
  have hc := h.cache
  subst hc
  cases q with
  | info i g =>
    simp only [paH, onCall, who, bxH_info, E_run_map, E_bothL]
    exact D.read j h.core i g _ _ (fun o a c' v' s' y' j' hc e1 e3 => hf _ _ _ _ _ _ _ _ j' (h.grow hc e1 e3)) fun _ => h0 _
  | opn i r =>
    simp only [paH, onCall, who, bxH_opn, E_run_map]
    split
    · rename_i ok
      simp only [E_run_bind, E_run_map, E_bothL]
      refine D.readAll j h.core i r.G _ _ (fun x a c' v' s' y' j' hc e1 e3 hx => ?_) fun _ => E_nonneg _ fun _ => h0 _
      have h' := h.grow hc e1 e3
      cases x with
      | false => simp only [Bool.false_eq_true, if_false, Prog.run, E_pure]; exact hf _ _ _ _ _ _ _ _ j' h'
      | true =>
        simp only [if_true, E_run_map, E_bothR, call, Prog.run, tgH_send, E_bind, E_pure]
        have := h'.send (hL _ _ ok.2.2.2) ok.2.1 ok.2.2.1 (by rw [put_self]; exact hx rfl)
        rw [put_twice, put_self] at this
        exact hf _ _ _ _ _ _ _ _ j' this
    · simp only [Prog.run, E_pure, put_id]; exact hf _ _ _ _ _ _ _ _ j h
  | get i r =>
    simp only [paH, onCall, who, bxH_get, E_run_map, Prog.run, E_pure, put_id, h.got]
    exact hf _ _ _ _ _ _ _ _ j h
theorem E_list {ps c v T sv s y} {b : BSt Pt Pb L X O} (j : D.J ((c, v), s) y) (h : Inv S B ps c v T sv b) {r V i k}
    (mi : i ∈ honest B.cor V) (ha : ∀ j ∈ honest B.cor V, b.Asked j r) (hk : ∀ j ∈ V, S.com j = k) :
    ∃ u, (∀ j ∈ V, S.list B.cor T u r j = S.trueList v (c.val B.x0) k r j ∧ (B.cor j = true ∨ (j, r, S.list B.cor T u r j) ∈ T)) ∧
      ∀ G, ((peeks (K := K) (fun q => (.inr (.inl (.inl q)) : RQ Pt A N)) shown (corShares B.cor r.G V)).run
        (onAdv net (both Y.hon (tgH B.cor)) (both Y.adv tgA)) (ps, (y, T))).E G = G (u, (ps, (y, T))) := by
  obtain ⟨w, hw⟩ := ha i mi
  obtain ⟨hr, -, -, hg, -⟩ := h.log _ hw
  dsimp only at hr hg
  have ki := hk i (List.mem_filter.1 mi).1
  obtain ⟨u, hu, eu⟩ := E_peeks (K := K) (fun q => (.inr (.inl (.inl q)) : RQ Pt A N)) shown
    (st := onAdv net (both Y.hon (tgH B.cor)) (both Y.adv tgA)) (s := (ps, (y, T)))
    (fun q => S.share (v.at K (q.1, S.com q.2)) (c.val B.x0 q.1) q.2) (corShares B.cor r.G V) fun ⟨g, j'⟩ m => by
      obtain ⟨m1, m2, m3⟩ := mem_corShares.1 m
      have := h.core.held i g (hg g m1)
      exact ⟨.inr (.inl (.inl (some _))), rfl, fun G => by
        simp only [onAdv, both, E_map, D.peek c v s y g j' j m3 this.1 (by rw [hk j' m2, ← ki]; exact this.2.1)]⟩
  exact ⟨u, fun j m => h.list hr hk ha hu m, eu⟩
theorem E_tags (ps : Pt → St Pt R Pb L X O) (s : σ) (T) (G) : (onAdv net (both st (tgH B.cor)) (both ad tgA) (ps, (s, T)) (.inr (.inr ()))).E G =
    G (.inr (.inr T), (ps, (s, T))) := by simp only [onAdv, both, tgA, E_map, E_pure]
theorem serve_net (hn : ∀ r, Takes S B quo net mk r) (hQ : Quo.Enough S B quo) {ps c v T sv s y} {b : BSt Pt Pb L X O}
    (j : D.J ((c, v), s) y) (h : Inv S B ps c v T sv b) {r V} (hs : V ⊆ r.W) (q : quo r.W V) (ne : honest B.cor V ≠ [])
    (ha : ∀ j ∈ honest B.cor V, b.Asked j r) :
    ∃ ps', Inv S B ps' c v T sv { b with allowed := (honest B.cor V).map (·, r) ++ b.allowed } ∧ ∀ G,
      ((relayStep S B.cor mk A C () (.inl (r, V))).run (onAdv net (both Y.hon (tgH B.cor)) (both Y.adv tgA)) (ps, (y, T))).E G =
        G ((.inl (r.fn (c.val B.x0)), ()), (ps', (y, T))) := by
  obtain ⟨i, l, e⟩ := List.exists_cons_of_ne_nil ne
  have mi : i ∈ honest B.cor V := e ▸ List.mem_cons_self ..
  obtain ⟨w, hw⟩ := ha i mi
  obtain ⟨hr, -, hq, -, -⟩ := h.log _ hw
  dsimp only at hr hq
  obtain ⟨k, hk, -⟩ := hQ V ⟨_, hq, q⟩
  obtain ⟨u, tl, eu⟩ := E_list D (net := net) j h mi ha hk
  have ts : ∀ i ∈ honest B.cor V, B.cor i = false ∧ Quo.Tests S quo i r V (S.list B.cor T u r) := fun i m => by
    obtain ⟨m1, m2⟩ := List.mem_filter.1 m
    obtain ⟨ρ, hρ⟩ := code_true S hr hk (fun g => v.at K (g, k)) (c.val B.x0)
    exact ⟨by simpa using m2, m1, hs, q, _, ρ, fun j mj a ha => by rw [(tl j mj).1, hk i m1]; exact hρ j mj a ha⟩
  obtain ⟨ps', h', e'⟩ := E_hand Y.hon Y.adv (hn r) hQ y (fun j m => (tl j m).2) _ h ts
  refine ⟨ps', h', fun G => ?_⟩
  have val := (Quo.passes hQ h (((tl i (List.mem_filter.1 mi).1).2).resolve_left (by simp [(ts i mi).1])) (ts i mi).2
    fun j m => (tl j (List.mem_filter.1 m).1).2).2
  have hd : ((honest B.cor V).head?.map S.com).getD 0 = S.com i := by rw [e]; rfl
  simp only [relayStep, E_ask, E_tags, E_run_bind, eu, E_run_map, e', hd, val]

noncomputable def fairH (B : BoxPar Pt X O) (s : BSt Pt Pb L X O × Nat) (q : BH Pt L X O) :
    SP Pt Pb X (BB Pb O × (BSt Pt Pb L X O × Nat)) := (bxH B s.1 q).map fun r => (r.1, (r.2, s.2))
noncomputable def fairN (Pb : Type) (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) (cap : Option Nat) :
    BSt Pt Pb L X O × Nat → Req Pt L X O × List Pt → SP Pt Pb X (O × (BSt Pt Pb L X O × Nat)) := (fair B quo cap).net
theorem serve_pass {M : Type} {ps c v T sv s y n} {b : BSt Pt Pb L X O} (j : D.J ((c, v), s) y) (h : Inv S B ps c v T sv b) (a : A)
    (f : (M ⊕ C) × ((BSt Pt Pb L X O × Nat) × Z.σ) → Rat)
    (f' : (M ⊕ C) × (Unit × ((Pt → St Pt R Pb L X O) × (Y.σ × List (Pt × Msg Pt R L X O)))) → Rat)
    (hf : ∀ a t t', Served D t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    ((Z.adv s a).map fun r => (Sum.inr r.1, ((b, n), r.2))).E f ≤
      (((inR (inL (inR (call a)))).map fun c => ((.inr c : M ⊕ C), ())).run (onAdv net (both Y.hon (tgH B.cor)) (both Y.adv tgA))
        (ps, y, T)).E fun r => f' (r.1.1, (r.1.2, r.2)) := by
  simp only [E_map, E_run_map, E_onAdvR, E_bothL, call, inR, E_ask]
  refine Rat.le_trans (D.adv c v s y a j _ (fun r => match r.1 with | .inr x => f' (.inr x, ((), ps, r.2, T)) | _ => 0)
    (fun x v' s' y' ev j' => hf _ _ ((), ps, y', T) ⟨c, v', v', j', h.vis ev (fun _ => rfl) fun _ x => x⟩)
    fun r => by split; exact h0 _; exact Rat.le_refl) (E_mono _ fun ⟨x, y'⟩ => ?_)
  cases x with
  | inl o => exact E_nonneg _ fun _ => h0 _
  | inr x => simp only [inR, E_ret]; exact Rat.le_refl

theorem serve_adv (hn : ∀ r, Takes S B quo net mk r) (hQ : Quo.Enough S B quo) (cap : Option Nat) {ps c v T sv s y n} {b : BSt Pt Pb L X O}
    (j : D.J ((c, v), s) y) (h : Inv S B ps c v T sv b) (q) (f : (O ⊕ C) × ((BSt Pt Pb L X O × Nat) × Z.σ) → Rat)
    (f' : (O ⊕ C) × (Unit × ((Pt → St Pt R Pb L X O) × (Y.σ × List (Pt × Msg Pt R L X O)))) → Rat)
    (hf : ∀ a t t', Served D t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (fairN Pb B quo cap) Z.hon Z.adv ((b, n), s) q).E f ≤ (wrap (relayStep S B.cor mk A C)
      (onAdv net (both Y.hon (tgH B.cor)) (both Y.adv tgA)) ((), ps, y, T) q).E f' := by
  rw [E_wrap]
  rcases q with ⟨r, V⟩ | a
  · show ((wrap (fairN Pb B quo cap) Z.hon ((b, n), s) (r, V)).map fun r => (Sum.inl r.1, r.2)).E f ≤ _
    simp only [wrap, fairN, fair, E_map]
    split
    · next ok =>
      obtain ⟨ps', h', e'⟩ := serve_net D hn hQ j h ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1
      refine Rat.le_trans ?_ (le_of_eq' (e' _).symm)
      rw [E_ret, ← h.cache]
      exact hf _ _ ((), ps', y, T) ⟨c, v, sv, j, h'⟩
    · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
  · exact serve_pass D j h a f _ (fun x t t' k => hf _ _ _ k) fun _ => h0 _
include D
theorem served (hL : Linear K B) {M : Type} (fN : BSt Pt Pb L X O × Nat → M → SP Pt Pb X (O × (BSt Pt Pb L X O × Nat)))
    (rs : Unit → M ⊕ A → RP Pt R L X O A C N ((O ⊕ C) × Unit))
    (ha : ∀ ps c v T sv s y n b, D.J ((c, v), s) y → Inv S B ps c v T sv b → ∀ q f f',
      (∀ a t t', Served D t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) → (onAdv fN Z.hon Z.adv ((b, n), s) q).E f ≤
        (wrap rs (onAdv net (both Y.hon (tgH B.cor)) (both Y.adv tgA)) ((), ps, y, T) q).E f') :
    Realizes 0 ((⟨_, (⟨fun _ => none, [], []⟩, 0), fairH B, fN⟩ : Proto _ _ _ _ _ _).on Z) ⟨Unit, (), rs⟩
      ((⟨Pt → St Pt R Pb L X O, fun _ => {}, paH S B, net⟩ : Proto _ _ _ _ _ _).on (Y.par (tags B.cor (Msg Pt R L X O)))) := by
  refine Le.of_sim (Served D) (fun f f' hf h0 => ?_) (fun ⟨⟨b, n⟩, s⟩ ⟨_, ps, y, T⟩ q ⟨c, v, sv, j, h⟩ f f' hf h0 => ?_)
    fun ⟨⟨b, n⟩, s⟩ ⟨_, ps, y, T⟩ q ⟨c, v, sv, j, h⟩ f f' hf h0 => ?_
  · refine Rat.le_trans (le_of_eq' (E_map _ Z.init f)) (Rat.le_trans (D.init _ (fun y => f' ((), (fun _ => {}), (y, [])))
      (fun v s y j => hf _ _ ⟨_, v, v, j, Inv.start v⟩) fun _ => h0 _) (le_of_eq' (Eq.symm ?_)))
    exact (E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun _ => (E_map _ _ _).trans (E_pure _ _))))
  · change _ × ((BSt Pt Pb L X O × Nat) × Z.σ) → Rat at f
    change _ × (Unit × ((Pt → St Pt R Pb L X O) × (Y.σ × List (Pt × Msg Pt R L X O)))) → Rat at f'
    show (wrap (fairH B) Z.hon ((b, n), s) q).E f ≤
      ((wrap (paH S B) (Y.par (tags B.cor (Msg Pt R L X O))).hon (ps, (y, T)) q).map fun r => (r.1, ((), r.2))).E f'
    rw [par_hon]
    refine Rat.le_trans (le_of_eq' ((E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _))) (Rat.le_trans ?_
      (le_of_eq' ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)).symm))
    exact serve_hon D hL j h q _ _ (fun a ps c v T s y b j h => hf _ _ _ ⟨c, v, sv, j, h⟩) fun _ => h0 _
  · have e : ((⟨Pt → St Pt R Pb L X O, fun _ => {}, paH S B, net⟩ : Proto _ _ _ _ _ _).on (Y.par (tags B.cor (Msg Pt R L X O)))).adv =
        onAdv net (both Y.hon (tgH B.cor)) (both Y.adv tgA) := by
      refine (on_adv _ _).trans ?_
      rw [par_hon, par_adv]; rfl
    have e' : ((⟨_, (⟨fun _ => none, [], []⟩, 0), fairH B, fN⟩ : Proto _ _ _ _ _ _).on Z).adv = onAdv fN Z.hon Z.adv := on_adv _ _
    have := ha _ _ _ _ _ _ _ n _ j h q f f' hf h0
    rw [← e, ← e'] at this
    exact this

theorem serves (hn : ∀ r, Takes S B quo net mk r) (hQ : Quo.Enough S B quo) (hL : Linear K B) (cap : Option Nat) :
    Realizes 0 ((fair B quo cap).on Z) (relay S B.cor mk A C)
      ((⟨Pt → St Pt R Pb L X O, fun _ => {}, paH S B, net⟩ : Proto _ _ _ _ _ _).on (Y.par (tags B.cor (Msg Pt R L X O)))) :=
  served D hL (fairN Pb B quo cap) _ fun _ _ _ _ _ _ _ _ _ j h => serve_adv D hn hQ cap j h
/-- **Completeness of openings on a linear sharing.** On true shares, a network that sends the true opening shares of the
corrupt members gets each value delivered to all honest members who asked for it. -/
theorem lss_serves (hQ : S.Quorum B.cor B.Q) (hL : Linear K B) (cap : Option Nat) :
    Realizes 0 ((fair B Late.whole cap).on Z) (relay S B.cor (fun i r _ e => (i, r, e)) A C) (engine (L := L) S B Y) :=
  serves D (net := paN S B) (fun r ps i V e T ci o ts tg σ st s G => by
    obtain rfl : V = r.W := ts.2.2.1
    simp only [paN, ci, Bool.false_eq_true, if_false, onList, o, ts.2.2.2, and_self, if_true, E_run_map, E_bothR, E_checkEach,
      eq_true tg, decide_true]) (fun _ ⟨W, q, e⟩ => hQ _ (e ▸ q)) hL cap
/-- **Completeness of delivery by a quorum**, with corrupt members in the quorum. -/
theorem _root_.Frm.Quo.quorum_serves (hQ : Quo.Enough S B quo) (hL : Linear K B) (cap : Option Nat) :
    Realizes 0 ((fair B quo cap).on Z) (relay S B.cor (fun i r V e => (i, r, V, e)) A C) (Quo.engine (L := L) S B quo Y) :=
  serves D (net := Quo.take Pb S B quo) (fun r ps i V e T ci o ts tg σ st s G => by
    simp only [Quo.take, if_pos (And.intro ci (And.intro o ts)), E_run_map, E_bothR, E_checkEach, eq_true tg, decide_true, if_true])
    hQ hL cap
end Frm.Lss
