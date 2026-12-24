import Frm.RunLiveEx
import Frm.LssServeInst
namespace Frm.Live
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Ad
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- All honest members of the set, one at least, have sent an opening share. -/
def Sent (cor : Pt → Bool) (T : List (Pt × Msg Pt R L X O)) (r : Req Pt L X O) : Prop :=
  (∀ j ∈ r.W, cor j = false → ∃ e, (j, r, e) ∈ T) ∧ ∃ j ∈ r.W, cor j = false
noncomputable def lssStep (S : Par Pt R K) (cor : Pt → Bool) (A C : Type) (_ : Unit) :
    VN Pt L X O ⊕ A → Lss.RP Pt R L X O A C (Dlv Pt R L X O) ((VD Pt L X O ⊕ C) × Unit)
  | .inl n => .ask (.inr (.inr ())) fun a => match a, n with
    | .inr (.inr T), .log => .ret (.inl (.log (T.map fun x => (x.1, x.2.1))), ())
    | .inr (.inr T), .allow i r => if (∃ e, (i, r, e) ∈ T) ∧ Sent cor T r then
        (peeks (K := K) (fun q => .inr (.inl (.inl q))) shown (corShares cor r.G r.W)).bind fun y =>
          .ask (.inl (i, r, S.list cor T y r)) fun _ => .ret (.inl (.bit true), ())
        else .ret (.inl (.bit false), ())
    | .inr (.inr T), .look r => if Sent cor T r then
        (peeks (K := K) (fun q => .inr (.inl (.inl q))) shown (corShares cor r.G r.W)).map fun y =>
          (.inl (.val (some (S.value (((honest cor r.W).head?.map S.com).getD 0) r.W (S.list cor T y r)))), ())
        else .ret (.inl (.val none), ())
    | _, _ => Prog.fail
  | .inr a => (inR (inL (inR (call a)))).map fun c => (.inr c, ())
/-- The relay for openings on a linear sharing: it reads the tags, and adds the true opening shares of the corrupt members. -/
noncomputable def lssRelay (S : Par Pt R K) (cor : Pt → Bool) (L X O A C : Type) [Mod K X] [Mod K O] :
    Simu (VN Pt L X O ⊕ A) (VD Pt L X O ⊕ C) (Lss.EA Pt R L X O ((Nat × Pt) ⊕ A)) (Lss.EC Pt R L X O (Option (R → X) ⊕ C)) :=
  ⟨Unit, (), lssStep S cor A C⟩

variable {S : Par Pt R K} {B : BoxPar Pt X O} {Z : Src Pt Pb X A C}
  {Y : Src Pt Pb (R → X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C)} (D : Deals S B.cor B.x0 Z Y)
def Hon (B : BoxPar Pt X O) (b : BSt Pt Pb L X O) : Prop := ∀ x ∈ b.log, B.cor x.1 = false
theorem hon_keeps {σ : Type} (st : SS σ Pt Pb X) {b : BSt Pt Pb L X O} (h : Hon B b) (q s) (f : (BB Pb O × BSt Pt Pb L X O) × σ → Rat) :
    ((bxH B b q).run st s).E f = ((bxH B b q).run st s).E fun r => if Hon B r.1.2 then f r else 0 := by
  cases q with
  | info i g => simp only [bxH_info, E_run_map]; exact E_congr _ fun r => (if_pos h).symm
  | get i r => simp only [bxH_get, E_ret]; exact (if_pos h).symm
  | opn i r =>
    simp only [bxH_opn]
    split
    · next ok =>
      simp only [E_run_map]
      refine E_congr _ fun ⟨⟨y, _⟩, _⟩ => (if_pos fun x m => ?_).symm
      cases y
      · exact h x m
      · exact (List.mem_cons.1 m).elim (fun e => e ▸ ok.1) (h x)
    · simp only [E_ret]; exact (if_pos h).symm
def Rl (x : BSt Pt Pb L X O × Z.σ) (y : Unit × ((Pt → St Pt R Pb L X O) × (Y.σ × List (Pt × Msg Pt R L X O)))) : Prop :=
  Hon B x.1 ∧ ∃ c v sv, D.J ((c, v), x.2) y.2.2.1 ∧ Inv S B y.2.1 c v y.2.2.2 sv x.1
theorem lss_net (hQ : S.Quorum B.cor B.Q) {ps c v T sv s y} {b : BSt Pt Pb L X O} (o : Hon B b) (j : D.J ((c, v), s) y)
    (h : Inv S B ps c v T sv b) (n) (f : (VD Pt L X O × BSt Pt Pb L X O) × Z.σ → Rat) (f')
    (hf : ∀ a b ps, Hon B b → Inv S B ps c v T sv b → f ((a, b), s) ≤ f' ((.inl a, ()), (ps, (y, T)))) :
    (((vbox B).net b n).run Z.hon s).E f ≤ ((lssStep S B.cor A C () (.inl n)).run
      (onAdv (paN S B) (both Y.hon (tgH B.cor)) (both Y.adv tgA)) (ps, (y, T))).E f' := by
  have as : ∀ i r, (∃ e, (i, r, e) ∈ T) ↔ b.Asked i r := fun i r => ⟨fun ⟨_, e⟩ => ⟨_, (h.of_tag e).1⟩, fun e => ⟨_, h.sent e⟩⟩
  have al : ∀ r, Sent B.cor T r ↔ All B.cor b.log r := fun r => by simp only [Sent, as]; rfl
  have key : ∀ r i, All B.cor b.log r → i ∈ r.W → B.cor i = false → ∃ u, (i, r, S.list B.cor T u r i) ∈ T ∧
      (∃ x, S.Code (S.com i) r.W (S.list B.cor T u r) x) ∧
      (∀ j ∈ r.W.filter (· ≠ i), B.cor j = true ∨ (j, r, S.list B.cor T u r j) ∈ T) ∧
      ∀ G, ((peeks (K := K) (fun q => (.inr (.inl (.inl q)) : RQ Pt A (Dlv Pt R L X O))) shown (corShares B.cor r.G r.W)).run
        (onAdv (paN S B) (both Y.hon (tgH B.cor)) (both Y.adv tgA)) (ps, (y, T))).E G = G (u, (ps, (y, T))) := fun r i a m ci => by
    obtain ⟨w, hw⟩ := a.1 i m ci
    obtain ⟨hr, -, hq, -, -⟩ := h.log _ hw
    obtain ⟨k, hk, -⟩ := hQ _ hq
    obtain ⟨u, tl, eu⟩ := E_list D (net := paN S B) j h (r := r) (V := r.W) (i := i) (List.mem_filter.2 ⟨m, by simp [ci]⟩)
      (fun x n => a.1 x (List.mem_filter.1 n).1 (by simpa using (List.mem_filter.1 n).2)) hk
    obtain ⟨ρ, hρ⟩ := Lss.code_true S hr hk (fun g => v.at K (g, k)) (c.val B.x0)
    exact ⟨u, (tl i m).2.resolve_left (by simp [ci]), ⟨_, ρ, fun x mx a ha => by rw [(tl x mx).1, hk i m]; exact hρ x mx a ha⟩,
      fun x n => (tl x (List.mem_filter.1 n).1).2, eu⟩
  simp only [lssStep, E_ask, E_tags]
  cases n with
  | log =>
    have : (T.map fun x => (x.1, x.2.1)) = b.log.map fun x => (x.1, x.2.1) := by rw [h.tags, List.map_map]; rfl
    simp only [vbox, E_ret, this]; exact hf _ _ _ o h
  | allow i r =>
    simp only [vbox, as, al]
    split
    · next x =>
      obtain ⟨w, hw⟩ := x.1
      obtain ⟨u, a1, a2, a3, eu⟩ := key r i x.2 (h.log _ hw).2.1 (o _ hw)
      have ci : B.cor i = false := o _ hw
      rw [E_run_bind, eu, E_ask]
      simp only [onAdv, wrap, E_map, paN, ci, Bool.false_eq_true, if_false, onList, (h.own _ _).2 a1, a2, and_self, if_true, E_run_map,
        E_bothR, E_checkEach, eq_true a3, decide_true, E_ret, (h.passes hQ a1 a2 a3).2]
      exact hf _ _ _ o (h.take x.1)
    · simp only [E_ret]; exact hf _ _ _ o h
  | look r =>
    simp only [vbox, al, E_ret]
    split
    · next x =>
      obtain ⟨i, l, e⟩ := List.exists_cons_of_ne_nil (l := honest B.cor r.W) (by
        obtain ⟨i, m, ci⟩ := x.2; exact List.ne_nil_of_mem (List.mem_filter.2 ⟨m, by simp [ci]⟩))
      have mi := List.mem_filter.1 (show i ∈ honest B.cor r.W from e ▸ List.mem_cons_self)
      obtain ⟨u, a1, a2, a3, eu⟩ := key r i x mi.1 (by simpa using mi.2)
      rw [E_run_map, eu, e, h.cache]
      simp only [List.head?, Option.map_some, Option.getD_some, (h.passes hQ a1 a2 a3).2]
      exact hf _ _ _ o h
    · simp only [E_ret]; exact hf _ _ _ o h
include D in
/-- **Openings on a linear sharing are complete**, on any dealer of true shares and with any corrupt members. -/
theorem lss_complete (hQ : S.Quorum B.cor B.Q) (hL : Linear K B) :
    Complete 0 B Z (engine (L := L) S B Y) (lssRelay S B.cor L X O A C) := by
  refine Le.of_sim (R := (vbox B).on Z) (R' := (lssRelay S B.cor L X O A C).on (engine S B Y)) (Rl D) (fun f f' hf h0 => ?_)
    (fun ⟨b, s⟩ ⟨_, ps, y, T⟩ q ⟨o, c, v, sv, j, h⟩ f f' hf h0 => ?_) fun ⟨b, s⟩ ⟨_, ps, y, T⟩ q ⟨o, c, v, sv, j, h⟩ f f' hf h0 => ?_
  · refine Rat.le_trans (le_of_eq' (E_map _ Z.init f)) (Rat.le_trans (D.init _ (fun y => f' ((), (fun _ => {}), (y, [])))
      (fun v s y j => hf _ _ ⟨nofun, _, v, v, j, Inv.start v⟩) fun _ => h0 _) (le_of_eq' (Eq.symm ?_)))
    exact (E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun _ => (E_map _ _ _).trans (E_pure _ _))))
  · change _ × (BSt Pt Pb L X O × Z.σ) → Rat at f
    change _ × (Unit × ((Pt → St Pt R Pb L X O) × (Y.σ × List (Pt × Msg Pt R L X O)))) → Rat at f'
    show (wrap (bxH B) Z.hon (b, s) q).E f ≤
      ((wrap (paH S B) (Y.par (tags B.cor (Msg Pt R L X O))).hon (ps, (y, T)) q).map fun r => (r.1, ((), r.2))).E f'
    rw [par_hon]
    refine le2 ((E_wrap _ _ _ _ _ _).trans (hon_keeps Z.hon o q s _)) ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) ?_
    refine serve_hon D hL j h q _ _ (fun a ps c v T s y b j h => ?_) fun _ => h0 _
    split
    · next o => exact hf _ _ _ ⟨o, c, v, sv, j, h⟩
    · exact h0 _
  · have e : (engine (L := L) S B Y).adv = onAdv (paN S B) (both Y.hon (tgH B.cor)) (both Y.adv tgA) := by
      refine (on_adv _ _).trans ?_
      rw [par_hon, par_adv]; rfl
    change _ × (BSt Pt Pb L X O × Z.σ) → Rat at f
    change _ × (Unit × ((Pt → St Pt R Pb L X O) × (Y.σ × List (Pt × Msg Pt R L X O)))) → Rat at f'
    show (((vbox B).on Z).adv (b, s) q).E f ≤ (wrap (lssStep S B.cor A C) (engine (L := L) S B Y).adv ((), ps, y, T) q).E f'
    rw [e]
    refine Run.leR (E_wrap _ _ _ _ _ _).symm ?_
    cases q with
    | inl n => exact leL (on_l (vbox B) Z b s n f) (lss_net D hQ o j h n _ _ fun a b ps o h => hf _ _ _ ⟨o, c, v, sv, j, h⟩)
    | inr a =>
      refine leL (on_r (vbox B) Z b s a f) ?_
      have := serve_pass D (net := paN S B) (n := 0) j h a (fun r => if r.2.1.1 = b then f (r.1, (b, r.2.2)) else 0) f'
        (fun x t t' ⟨c, v, sv, j, h⟩ => by
          split
          · next e => exact hf _ _ _ ⟨o, c, v, sv, j, e ▸ h⟩
          · exact h0 _) h0
      rw [E_map] at this
      exact leL (E_congr _ fun r => (if_pos rfl).symm) this

/-- Openings on the ordinary dealer of the standard source are complete. -/
theorem dealer_complete (hx : B.x0 = 0) (hQ : S.Quorum B.cor B.Q) (hL : Linear K B) (hc : ∀ i, S.com i = 0) {U : Dist (Nat → X)}
    (hU : U.mass = 1) (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat) :
    Complete 0 B (Std.stdSrc gen pub D mk n) (engine (L := L) S B (Dl.dealer S B.cor U gen pub D mk n)) (lssRelay S B.cor L X O _ _) :=
  lss_complete (hx ▸ Dl.stdDeals B.cor gen pub D mk n hc hU) hQ hL

/-- **Schnorr signatures on Shamir shares from the ordinary dealer**: for each allowed set with at least d + 1 honest members and any
corrupt members, three rounds give a valid signature with probability 1. -/
theorem schnorr_shamir {Y In HX HY : Type} [Mod K Y] (S : Sig.Sigma K X Y In HX HY) (P : Frm.Pol Pt) {pt inv : Pt → K} {bad d W}
    (hp : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) (ok : P.ok W) (nd : W.Nodup) (hW : d + 1 ≤ (W.filter fun j => !P.cor j).length)
    (hg : S.gen.mass = 1) (hX : S.uX ≠ []) {U : Dist (Nat → X)} (hU : U.mass = 1) {uY : List HY} (hY : uY ≠ []) {n g : Nat}
    (lt : g < n) (m : In) :
    let Sh := shamir (fun _ => 0) (fun _ => d) pt inv bad
    let B := Ev.linBox K P.cor (fun W => W.Nodup ∧ d + 1 ≤ (W.filter fun j => !P.cor j).length) (0 : X)
    let V := W.filter fun i => !P.cor i
    1 ≤ Ev.pr (scheme (Sig.late S) P uY (engine Sh B (Dl.dealer Sh P.cor U S.gen S.alg.pub (fun _ => unif S.uX) Sig.mkSlot n)))
      ((((lssRelay Sh P.cor _ X _ _ _).left HX HY).right _ _).absorb
        (honestRun (setup V W (some g)) true V none g m 2 (verify S m))) := by
  intro Sh B V
  obtain ⟨i, mi⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (Nat.succ_pos d) hW)
  have := schnorr_complete S P ok (Q := B.Q) ⟨nd, hW⟩ nd ⟨i, by simpa using mi⟩ hg hX hY lt m
    (dealer_complete (S := Sh) (B := B) rfl (shamir_quorum (fun i j e _ => hp i j e) fun W q => ⟨q.1, 0, fun _ _ => rfl, q.2⟩)
      (fun _ _ h => h) (fun _ => rfl) hU _ _ _ _ n)
  exact Run.leR (Rat.add_zero _) this

end Frm.Live
