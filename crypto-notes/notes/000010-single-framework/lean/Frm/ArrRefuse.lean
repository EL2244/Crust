import Frm.ArrComplete
import Frm.ArrMutBase
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sum
variable {Pt In X O A C : Type}

section cut
variable (G : List Nat) (W : List Pt) (nx : In → List O → Option ((Nat → X) → O)) (o0 : O) (kind : Nat → Kind)
/-- The same steps, each with the constant map o0. -/
def blank (m : In) (vs : List O) : Option ((Nat → X) → O) := (nx m vs).map fun _ _ => o0
def SamePh : Ph Pt Unit In X O → Ph Pt Unit In X O → Prop
  | .idle, .idle => True
  | .done, .done => True
  | .at p V m cl _, .at p' V' m' cl' _ => p = p' ∧ V = W ∧ V' = W ∧ m = m' ∧ vals cl = vals cl'
  | _, _ => False
def SameSt (s s' : PS Pt Unit In Unit X O) : Prop := s.appr = s'.appr ∧ SamePh W (s.ph ()) (s'.ph ())
variable {G W nx o0 kind} {Q' : GReq Pt (Lab Unit In) X O → Prop} {L : Res (SH' Pt In Unit X O Empty) (BB Unit O ⊕ Empty) A C}
  (hL : ∀ s i x (F : _ × L.σ → Rat), ¬ Q' x → (L.hon s (.inl (.inr (i, x)))).E F = F (.inl (.bit false), s))
  (hx : ∀ m (cl : List (Claim X O)) φ, nx m (vals cl) = some φ → (cl = [] ∧ φ = fun _ => o0) ∨
    ∀ (cl' : List (Claim X O)) φ', cl'.length = cl.length → ¬ Q' (req (prog true G W nx o0) kind () W m cl' φ'))
include hL hx
theorem advance_cut (i : Pt) (p : List Unit) (m : In) {cl cl' : List (Claim X O)} (e : vals cl = vals cl') (z : L.σ)
    (f f' : Ph Pt Unit In X O × L.σ → Rat) (h : ∀ x x' t, SamePh W x x' → f (x, t) ≤ f' (x', t)) :
    ((Sum.advance (prog true G W nx o0) kind i () p W m cl).run L.hon z).E f ≤
      ((Sum.advance (prog true G W (blank nx o0) o0) kind i () p W m cl').run L.hon z).E f' := by
  have l : cl'.length = cl.length := by simpa [vals] using congrArg List.length e.symm
  simp only [Sum.advance, prog, HP.prog, inR, Prog.bind, blank, ← e, l]
  cases k : nx m (vals cl) with
  | none => simp only [Option.map_none, E_ret]; exact h _ _ _ trivial
  | some φ =>
    simp only [Option.map_some]
    split
    · simp only [E_ret]; exact h _ _ _ ⟨rfl, rfl, rfl, rfl, e⟩
    · simp only [E_ask, E_ret]
      rcases hx m cl φ k with ⟨rfl, rfl⟩ | n
      · obtain rfl := List.length_eq_zero_iff.1 l
        exact E_mono _ fun r => h _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
      · refine le2 (hL _ _ _ _ (n cl φ rfl)) (hL _ _ _ _ (n cl' (fun _ => o0) l)) ?_
        exact h _ _ _ ⟨rfl, rfl, rfl, rfl, e⟩
theorem party_cut (ok : List Pt → Prop) (i : Pt) {s s' : PS Pt Unit In Unit X O} (r : SameSt W s s') (x : Sum.Act Unit In O) (z : L.σ)
    (f f' : PS Pt Unit In Unit X O × L.σ → Rat) (h : ∀ t t' y, SameSt W t t' → f (t, y) ≤ f' (t', y)) :
    ((Sum.party (prog true G W nx o0) kind ok i s x).run L.hon z).E f ≤
      ((Sum.party (prog true G W (blank nx o0) o0) kind ok i s' x).run L.hon z).E f' := by
  have up : ∀ a b y, SamePh W a b → f ({ s with ph := put s.ph () a }, y) ≤ f' ({ s' with ph := put s'.ph () b }, y) :=
    fun a b y k => h _ _ _ ⟨r.1, by simpa only [put_self] using k⟩
  have r2 := r.2
  have same : f (s, z) ≤ f' (s', z) := h _ _ _ r
  rcases x with ⟨⟨⟩, m⟩ | ⟨⟨⟩, v⟩ <;> simp only [Sum.party] <;> cases a : s.ph () <;> cases b : s'.ph () <;>
    simp only [a, b, SamePh] at r2 <;> simp only [E_ret, same]
  · simp only [E_run_bind]
    refine E_mono _ fun y => ?_
    cases y.1 with
    | none => simp only [Option.bind_none, E_ret]; exact h _ _ _ r
    | some p =>
      simp only [Option.bind_some, prog, Option.map_some, ← r.1]
      split
      · simp only [E_run_map]; exact advance_cut hL hx i p m rfl _ _ _ fun a b y k => by have := up a b y k; rwa [← r.1] at this
      · simp only [E_ret]; exact h _ _ _ r
  · obtain ⟨rfl, rfl, rfl, rfl, e⟩ := r2
    simp only [E_run_map]
    exact advance_cut hL hx i _ _ (by simp only [vals, List.map_append] at e ⊢; rw [e]; rfl) _ _ _ up
/-- **If the layer refuses all requests but a first one with a constant map, the maps of the program play no role.** -/
theorem cut_le (P : Pol Pt) : Le 0 ((runS (prog true G W nx o0) kind P).on L) ((runS (prog true G W (blank nx o0) o0) kind P).on L) := by
  have up : ∀ {ps ps' : Pt → PS Pt Unit In Unit X O} (i t t'), (∀ j, SameSt W (ps j) (ps' j)) → SameSt W t t' →
      ∀ j, SameSt W (put ps i t j) (put ps' i t' j) := fun i t t' h k j => by
    by_cases e : j = i
    · rw [e, put_self, put_self]; exact k
    · rw [put_ne _ _ e, put_ne _ _ e]; exact h j
  refine Le.of_sim (fun s s' => s.2 = s'.2 ∧ ∀ j, SameSt W (s.1 j) (s'.1 j)) (fun f f' h _ => ?_)
    (fun ⟨ps, z⟩ ⟨ps', _⟩ q ⟨e, r⟩ f f' h _ => ?_) fun ⟨ps, z⟩ ⟨ps', _⟩ q ⟨e, r⟩ f f' h _ => ?_
  · exact le2 (E_map ..) (E_map ..) (E_mono _ fun s => h _ _ ⟨rfl, fun _ => ⟨rfl, trivial⟩⟩)
  · cases e
    refine le2 (E_wrap ..) (E_wrap ..) ?_
    cases q with
    | hash x => exact x.elim
    | approve a => exact le2 (E_ret ..) (E_ret ..) (h _ _ _ ⟨rfl, up _ _ _ r ⟨congrArg (a :: ·) (r _).1, (r _).2⟩⟩)
    | key i => exact le2 (E_ask ..) (E_ask ..) (E_mono _ fun y => le2 (E_ret ..) (E_ret ..) (h _ _ _ ⟨rfl, r⟩))
  · cases e
    cases q with
    | inr q => exact le2 (E_map ..) (E_map ..) (E_mono _ fun y => h _ _ _ ⟨rfl, r⟩)
    | inl q =>
      refine le2 (Late.on_advL ..) (Late.on_advL ..) ?_
      simp only [runS]
      split
      · exact le2 (E_ret ..) (E_ret ..) (h _ _ _ ⟨rfl, r⟩)
      · refine le2 (E_run_map ..) (E_run_map ..) ?_
        exact party_cut hL hx P.ok q.1 (r q.1) q.2 z _ _ fun t t' y k => h _ (_, y) (_, y) ⟨rfl, up q.1 t t' r k⟩
end cut

section win
variable {K : Type} [CommRing K] [Mod K X] {ρ : Rule Pt Unit In Unit X}
/-- Open 0, then record 1. -/
def late1 (K : Type) [CommRing K] [Mod K X] (_ : In) : List X → Option ((Nat → X) → X)
  | [] => some fun _ => (0 : X)
  | [_] => some fun v => v 1
  | _ => none
/-- Give the approvals l, run the session q, and guess its second value. -/
def grab (x0 : X) (l : List (Appr Pt In)) (q : Call Pt Unit In Unit X) : Prog (AQ Pt Unit In Unit X Empty X) (AB Unit X Empty Unit) Unit :=
  (Arr.approveAll l).bind fun _ => .ask (.inr (.inl q)) fun b => match b with
    | .inr (.inl vs) => .ask (.inr (.inr (.inl (vs.getD 1 x0)))) fun _ => .ret ()
    | _ => .ret ()
theorem grab_only (x0 : X) (l : List (Appr Pt In)) (q) : Only (Sum.elim (okH l) any) (grab x0 l q) := by
  have : ∀ l' : List (Appr Pt In), l' ⊆ l → Only (Sum.elim (okH l) any)
      (Arr.approveAll l' : Prog (AQ Pt Unit In Unit X Empty X) (AB Unit X Empty Unit) Unit) := fun l' => by
    induction l' with
    | nil => exact fun _ => trivial
    | cons x l' ih => exact fun h => ⟨h List.mem_cons_self, fun _ => ih fun _ m => h (List.mem_cons_of_mem _ m)⟩
  refine (this l fun _ m => m).bind fun _ => ⟨trivial, fun b => ?_⟩
  dsimp only; split
  · exact ⟨trivial, fun _ => trivial⟩
  · trivial
theorem grab_wins {P : Pol Pt} {W : List Pt} {d : Dist X} (hd : d.mass = 1) {l : List (Appr Pt In)} {m : In} {said} (i : Pt)
    (h0 : honest P.cor W ≠ []) (hm : ρ.may ⟨(), [()], m, W, W, 2, said⟩ l.reverse) (hc : ρ.cap = none)
    (he : ∀ vs, ρ.ends ⟨(), [()], m, W, W, 2, said⟩ vs) :
    1 ≤ ((check i (grab 0 l ⟨(), [()], m, W, W, 2, said⟩)).out
      (sessions (prog true [1] W (late1 K) 0) P.cor ρ 0 [] (vault Pt d fun x _ => x)).sys).E ind := by
  refine Rat.le_trans (le_of_eq' hd.symm) (le_of_eq' (Eq.symm ?_))
  refine (E_out ..).trans ((E_auI (P := P) _).trans ((E_map (fun z => ((z, none) : X × Option X)) d _).trans (E_congr _ fun x => ?_)))
  obtain ⟨c, a, -, k, ld⟩ := loadAll_hold (st := (vault Pt d fun x _ => x).hon) (s := (x, none)) (rc := fun _ => ((), x)) (G := [1])
    (honest P.cor W) (fun _ => none) (fun _ _ g m => by cases List.mem_singleton.1 m; rfl) nofun
  have v : c.val 0 1 = x := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (k h0 1 List.mem_cons_self)
    simp only [Cache.val, hz, Option.map_some, Option.getD_some, a 1 z hz]
  refine (E_check ..).trans ((E_run_bind ..).trans ((run_approve ..).trans ((E_ask ..).trans ((run_call ..).trans ?_))))
  simp only [auto, List.append_nil]
  rw [if_pos ⟨List.not_mem_nil, h0, hm, by rw [hc]; exact nofun⟩]
  refine (E_run_bind ..).trans ((E_lowL (vault Pt d fun x _ => x) [] ..).trans ((ld _).trans ?_))
  dsimp only
  rw [if_pos ⟨rfl, pubs_agree a _ (k h0)⟩]
  simp only [Std.trace, prog, late1, Std.hbind, HP.prog, inR, Prog.bind, List.nil_append, List.cons_append, he, if_true, v]
  refine (E_ret ..).trans ((E_ask ..).trans ((sys_inr ..).trans ((auA_r (P := P) ..).trans ((Sum.lowA_src ..).trans ((E_pure ..).trans
    ((E_ret ..).trans ((sys_inl ..).trans ((auH_key (P := P) ..).trans ?_))))))))
  have := keep_some c 0 ((), x)
  simp only [read1, E_ask, vault, rd, E_pure, List.getD_cons_succ, List.getD_cons_zero, Option.none_or, ne_eq, not_true_eq_false, and_false,
    if_false, E_ret]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 this
  rw [hz]; rfl
end win

variable {K : Type} [CommRing K] [Mod K X] {a : Arr} (w : World a) (E : Env a K X X) {u : List X} (W : List (Fin a.N))
  (G : a.form = .gated → Gate a K Unit Unit X X E.pad)
/-- No network obtains from the system p what the machine I returns, up to an error below c. -/
def Denies {H B N D : Type} (p : Pack H B A C) (I : Res H B N D) (c : Rat) : Prop := ∀ net δ, Realizes δ I net p.R → c ≤ δ
/-- The program that opens 0 and then a hidden value fits, its session on W is admitted once the honest members approve, and no
network obtains its values from the system on Sh, up to an error below 1 − 1 / |u|. -/
def Refused (u : List X) : Prop :=
  let Γ := prog true [1] W (late1 K) (0 : X)
  let S := vault (Fin a.N) (unif u) fun x _ => x
  Fits a K (Lin K) Γ ∧
  (rule a w E Γ G).may ⟨(), [()], (), W, W, 2, fun _ => 0⟩ ((honest (cor a w) W).map (·, (), none)).reverse ∧
  Denies (onSh w E Γ [] S G).toPack (sessions Γ (cor a w) (rule a w E Γ G) 0 [] S) (1 - (u.length : Rat)⁻¹)
theorem fits_cut (ho : a.cls.once = true) (hd : a.cls.depthOne = false) :
    Fits a K (Lin K) (prog (In := Unit) true [1] W (late1 K) (0 : X)) ∧ Fits a K (Lin K) (prog (In := Unit) true [1] W (blank (late1 K) 0) (0 : X)) := by
  have z : Lin K [1] fun _ : Nat → X => (0 : X) := ⟨(Lss.lin_echo (K := K)).lin, fun _ _ _ => rfl⟩
  refine ⟨⟨ho.symm, fun h => absurd (hd.symm.trans h) nofun, fun _ _ m vs φ h => ?_, rfl⟩,
    ⟨ho.symm, fun h => absurd (hd.symm.trans h) nofun, fun _ _ m vs φ h => ?_, rfl⟩⟩
  · match vs, h with
    | [], h => cases h; exact z
    | [_], h => cases h; exact ⟨fun _ _ _ => rfl, fun _ _ e => e 1 List.mem_cons_self⟩
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact z
variable {w E W G}
theorem denies (hn : u.Nodup) (hu : u ≠ []) (h0 : honest (cor a w) W ≠ []) {ρ : Rule (Fin a.N) Unit Unit Unit X}
    {l : List (Appr (Fin a.N) Unit)}
    (hm : ρ.may ⟨(), [()], (), W, W, 2, fun _ => 0⟩ l.reverse) (hc : ρ.cap = none) (he : ∀ q vs, ρ.ends q vs)
    {R R' : Res (SH (Fin a.N) Unit Empty) (SB Unit Empty) A C} (le : Le 0 R R') {σ}
    (h : Realizes 0 R' σ (ideal (prog true [1] W (blank (late1 K) 0) 0) (pol a w) 0 [] (vault (Fin a.N) (unif u) fun x _ => x)))
    (net δ) (k : Realizes δ (sessions (prog true [1] W (late1 K) 0) (cor a w) ρ 0 [] (vault (Fin a.N) (unif u) fun x _ => x)) net R) :
    1 - (u.length : Rat)⁻¹ ≤ δ := by
  obtain ⟨i, -⟩ := List.exists_mem_of_ne_nil _ h0
  have hid : Bound l (unif u) id (u.length : Rat)⁻¹ (stI true [1] W (blank (late1 K) 0) 0 (pol a w) 0 (unif u) fun x _ => x)
      (fun x _ => x) {} :=
    hidden true [1] W 0 0 (unif u) (Safe := fun _ _ => True) (Spent := fun _ => False) (unif_guess hn) (natInv_nonneg _)
      (fun m vs φ _ h => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨fun _ _ _ => rfl, 0, fun _ => rfl, trivial⟩)
      (fun _ _ _ _ _ => .inl trivial) _ ⟨nofun, nofun, nofun⟩
  have win := grab_wins (K := K) (P := pol a w) (mass_unif hu) i h0 hm hc (he _)
  have r := k.trans (le.realizes h)
  have := fails true [1] W 0 0 (unif u) i (grab_only 0 l _) hid win r
  rwa [Rat.add_zero, Rat.add_zero] at this
theorem approved (i) (x : i ∈ W) (c : cor a w i = false) :
    Approved ((honest (cor a w) W).map (·, (), (none : Option (List (Fin a.N))))).reverse i W () :=
  .inl (List.mem_reverse.2 (List.mem_map.2 ⟨i, mem_honest.2 ⟨x, c⟩, rfl⟩))
/-- **Depth 1 is needed.** One sum under pads does not open the second value of a program. -/
theorem depth_needed (hs : a.Secure) (e : a.form = .sum) (hd : a.cls.depthOne = false) (hW : Big a W) (hn : u.Nodup) (hu : u ≠ []) :
    Refused w E W G u := by
  have s := hs.2
  rw [e] at s
  have ng : a.form ≠ .gated := by rw [e]; nofun
  have f := fits_cut (K := K) (X := X) W s.2.1 hd
  have h0 : honest (cor a w) W ≠ [] := fun z => by
    have := honest_len w hW.1; have := hW.2; have := hs.1; simp only [z, List.length_nil] at *; omega
  have hm : (rule a w E (prog true [1] W (late1 K) (0 : X)) G).may ⟨(), [()], (), W, W, 2, fun _ => 0⟩
      ((honest (cor a w) W).map (·, (), none)).reverse :=
    ⟨Nat.two_pos, hW, fun z => absurd z ng, by simp only [e]; exact ⟨rfl, trivial, approved⟩⟩
  refine ⟨f.1, hm, ?_⟩
  have sec := arrangement_of_secure (w := w) (E := E) (uY := []) (S := vault (Fin a.N) (unif u) fun x _ => x) hs f.2 (Realizes.refl _) G
    fun z => absurd z ng
  rw [onSh, full_pack]
  unfold build target err at sec
  unfold build
  simp only [dif_neg ng, e, s.1] at sec ⊢
  refine denies hn hu h0 hm (by simp only [rule, cap, s.1]) (fun _ _ z => absurd z ng) (cut_le (Q' := Plain a) (fun z i x F n => ?_)
    (fun m cl φ k => ?_) _) sec
  · refine (E_map ..).trans ((E_wrap ..).trans ?_)
    simp only [summers, sumH, n, false_and, and_false, if_false]; exact E_ret ..
  · cases cl with
    | nil => cases k; exact .inl ⟨rfl, rfl⟩
    | cons c cl => exact .inr fun cl' φ' l q => by simpa [req, Sum.first, l] using q.1
/-- **T ≥ 2g + 1 is needed.** Conditional release among at most 2g parties opens nothing, although the masks serve the session. -/
theorem product_needed (hs : a.Secure) (e : a.form = .gated) (hd : a.cls.depthOne = false) (hW : Big a W) (hl : W.length ≤ 2 * a.deg)
    (h0 : honest (cor a w) W ≠ []) (hk : ∀ n, (G e).kind n ≠ .silent ∧ (2 ≤ n → (G e).kind n ≠ .sum))
    (hG : Masks (G e) (prog true [1] W (late1 K) (0 : X)) ⟨(), [()], (), W, W, 2, fun _ => 0⟩) (hn : u.Nodup) (hu : u ≠ []) :
    Refused w E W G u := by
  have s := hs.2
  rw [e] at s
  have f := fits_cut (K := K) (X := X) W s.2.1 hd
  have hm : (rule a w E (prog true [1] W (late1 K) (0 : X)) G).may ⟨(), [()], (), W, W, 2, fun _ => 0⟩
      ((honest (cor a w) W).map (·, (), none)).reverse :=
    ⟨Nat.two_pos, hW, fun _ => hG, by simp only [e]; exact ⟨rfl, trivial, approved⟩⟩
  refine ⟨f.1, hm, ?_⟩
  have sec := gatedOn_ok (w := w) (uY := []) (S := vault (Fin a.N) (unif u) fun x _ => x) hs.1 s.2.1 s.2.2.1 f.2 (G e)
    (.inl fun n h => (hk n).2 h) (Realizes.refl _)
  rw [onSh, full_pack, build, dif_pos e]
  letI := (G e).mod
  refine denies hn hu h0 hm (by simp only [rule, cap, s.1]) (fun _ _ _ k _ _ z => absurd z (hk _).1)
    (cut_le (Q' := GateSets (G e).V (G e).at' (fun _ => 0) (fun _ => a.deg) (G e).set) (fun z i x F n => ?_)
      (fun m cl φ k => .inr fun cl' φ' _ ⟨_, ⟨_, _, q⟩, _⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le q hl)) _) sec
  refine (E_map ..).trans ((E_wrap ..).trans ?_)
  simp only [gater, n, false_and, and_false, if_false]; exact E_ret ..

end Frm.Arr.Mut
