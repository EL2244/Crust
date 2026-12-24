import Frm.GatMutMask
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Sum
set_option linter.unusedSectionVars false
variable {Pt R K L X Pb A C σ : Type} [Field K] [Mod K X]

/-- Activate the parties l for the request r and add their messages. -/
def collect (r : GReq Pt L X K) : List Pt → Prog ((Pt × GReq Pt L X K) ⊕ A) (Option K ⊕ C) K
  | [] => .ret 0
  | i :: l => .ask (.inl (i, r)) fun a => (collect r l).map fun s => (match a with | .inl (some m) => m | _ => 0) + s
theorem E_collect {loc : Loc Pt R L X K} {cor : Pt → Bool} {d : Dist K} (hd : d.mass = 1) (st : SS σ Pt Pb (R → X))
    (ad : Step (σ × PadSt Pt L X K) A C) (r : GReq Pt L X K) (sh : Pt → Cache Pb (R → X)) (z : σ) (c) :
    ∀ (l : List Pt) (mr : Pt → Mark Pt L X K) (pd : Msgs Pt L X K), l ≠ [] → l.Nodup →
      (∀ i ∈ l, (mr i).asked r = true ∧ (mr i).sent r = false ∧ i ∉ keys (pd r) ∧ i ∈ r.r.W ∧ cor i = false) →
      (∀ j ∈ r.r.W, cor j = false → j ∈ l ∨ j ∈ keys (pd r)) → ∀ G : K × (QSt Pt R Pb L X K × (σ × PadSt Pt L X K)) → Rat,
      (∀ mr' pd', (∀ i, (mr' i).asked = (mr i).asked ∧ ∀ y, y ≠ r → (mr' i).sent y = (mr i).sent y) → (∀ y, y ≠ r → pd' y = pd y) →
        G (msum K l (fun i => loc r i ((sh i).val fun _ => 0)) - msum K (pd r) (·.2) - corSum K cor c r, ((sh, mr'), (z, (c, pd')))) = 1) →
      ((collect r l).run (onAdv (quadN (K := K) loc) (both st (paAll K cor d)) ad) ((sh, mr), (z, (c, pd)))).E G = 1
  | [], _, _, h, _, _, _, _, _ => absurd rfl h
  | i :: l, mr, pd, _, nd, h, cv, G, hG => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h i (List.mem_cons_self ..)
    have nd' := List.nodup_cons.1 nd
    have fr : ∀ j, (put mr i { mr i with sent := put (mr i).sent r true } j).asked = (mr j).asked ∧
        ∀ y, y ≠ r → (put mr i { mr i with sent := put (mr i).sent r true } j).sent y = (mr j).sent y := fun j => by
      by_cases e : j = i
      · subst e; rw [put_self]; exact ⟨rfl, fun y n => put_ne _ _ n⟩
      · rw [put_ne _ _ e]; exact ⟨rfl, fun _ _ => rfl⟩
    rw [collect, E_ask]
    simp only [onAdv, E_map, E_wrap, quadN, a1, a2, and_self, if_true, E_run_map, E_bothR, E_call]
    rw [paAll_new a3, E_map]
    cases l with
    | nil =>
      rw [if_pos (show Last cor (pd r) r.r.W i from fun j w o n => (cv j w o).resolve_left fun m => n (List.mem_singleton.1 m)), E_pure]
      refine (E_ret _ _ _ _).trans (Eq.trans (congrArg (fun v => G (v, _)) ?_) (hG _ _ fr fun y n => put_ne _ _ n))
      show loc r i _ + (-1 * _ + -1 * _) + 0 = loc r i _ + 0 - _ - _
      grind
    | cons j l =>
      obtain ⟨-, -, b3, b4, b5⟩ := h j (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [if_neg fun x => b3 (x j b4 b5 fun e => nd'.1 (e ▸ List.mem_cons_self ..))]
      refine (E_congr _ fun p => ?_).trans hd
      refine E_collect hd st ad r sh z c (j :: l) _ _ nofun nd'.2 (fun k m => ?_) (fun k w o => ?_) _ fun mr' pd' f1 f2 => ?_
      · have ne : k ≠ i := fun e => nd'.1 (e ▸ m)
        obtain ⟨c1, c2, c3, c4⟩ := h k (List.mem_cons_of_mem _ m)
        rw [put_ne _ _ ne, put_self]
        exact ⟨c1, c2, fun x => (List.mem_cons.1 x).elim ne c3, c4⟩
      · rw [put_self]
        rcases cv k w o with m | m
        · exact (List.mem_cons.1 m).elim (fun e => .inr (e ▸ List.mem_cons_self ..)) .inl
        · exact .inr (List.mem_cons_of_mem _ m)
      · refine Eq.trans (congrArg (fun v => G (v, ((sh, mr'), (z, (c, pd'))))) ?_) (hG mr' pd' (fun k => ⟨(f1 k).1.trans (fr k).1, fun y n => ((f1 k).2 y n).trans ((fr k).2 y n)⟩)
          fun y n => (f2 y n).trans (put_ne _ _ n))
        simp only [put_self, msum_cons]
        show loc r i _ + p + (loc r j _ + _ - (p + _) - _) = loc r i _ + (loc r j _ + _) - _ - _
        grind
section layer
variable {M U : Type} [Mod K M] {D : Dist U} {d : Dist K} (V : Cover K U M D d) (γ : GReq Pt L K K → Nat) (B : BoxPar Pt K K)
  (Q' : GReq Pt L K K → Prop) (S : Par Pt R K) (co : List Pt → Pt × R → K)
noncomputable def dl : SS ((Cache K (K × M) × Vis (K × M)) × (U × K)) Pt K (R → K × M) :=
  wrap (dlH S B.cor (B.x0, V.m0)) (mH sH (em V))
abbrev z0 (K M : Type) [Field K] [Mod K M] : Nat → K × M := Vis.at K (fun _ => none) (0, 0)
def Low (u : U) (x : K) (c : Cache K (K × M)) (v : Vis (K × M)) : Prop :=
  Has (fun g => (x, (x, V.cov u g))) c ∧ ∀ k, v.at K k = z0 K M
noncomputable abbrev shares (u : U) (x : K) (i : Pt) : Nat → K × (R → K × M) := fun g => (x, S.share (z0 K M) (x, V.cov u g) i)
theorem dl_read {u x c v} (h : Low V u x c v) (i : Pt) {sh : Cache K (R → K × M)} (hs : Has (shares V S u x i) sh) (g : Nat) :
    ∃ c' v', Low V u x c' v' ∧ ∀ G, ((read1 sh i g).run (dl V B S) ((c, v), (u, x))).E G =
      G ((some x, sh.keep g (shares V S u x i g)), ((c', v'), (u, x))) :=
  ⟨c.keep g (x, (x, V.cov u g)), v.fix K (g, S.com i), ⟨(h.1.keep g).1, fun k => (Vis.fix_at ..).trans (h.2 k)⟩, fun G => by
    have k := (h.1.keep g).2
    rw [read1, E_ask, dl, E_wrap, dlH_eq, E_run_map, h.1.read (src_read V u x)]
    simp only [Cache.val, k, Option.map_some, Option.getD_some, h.2, E_ret, (hs.keep g).2]⟩
variable {rs : Us Pt L K → Us Pt L K} {l0 : List (Pt × GReq Pt L K K)}
theorem run_layer (hr : ∀ s, From l0 s → From l0 (rs s) ∧ ∀ e ∈ l0, Live γ (rs s e.1) e.2)
    (ho : ∀ e ∈ l0, (B.cor e.1 = false ∧ e.1 ∈ e.2.r.W ∧ Q' e.2 ∧ e.2.Ok B) ∧ e.2.r.G = [0]) (u : U) (x : K)
    (pa : Step σ (Pt × LReq Pt L K M K) K) (t : σ) :
    ∀ (l : List (Pt × GReq Pt L K K)), (∀ e ∈ l, e ∈ l0) → ∀ (s : Us Pt L K) (sh : Pt → Cache K (R → K × M))
      (mr : Pt → Mark Pt (LL Pt L K K) (K × M) K) c v, From l0 s → Low V u x c v → (∀ i, Has (shares V S u x i) (sh i)) →
      ∃ s' sh' mr' c' v', Low V u x c' v' ∧ (∀ i, Has (shares V S u x i) (sh' i)) ∧ (∀ i, (mr' i).sent = (mr i).sent) ∧
      (∀ i y, ((mr i).asked y = true ∧ (sh i 0).isSome) ∨ (∃ r, (i, r) ∈ l ∧ y = tr V γ r true) → (mr' i).asked y = true ∧ (sh' i 0).isSome) ∧
      ∀ G, ((asks l).run (wrap (fun s q => gtH V γ B Q' (rs s) q) (wrap (quadH B.cor (Below V γ B Q')) (both (dl V B S) pa)))
        (s, ((sh, mr), (((c, v), (u, x)), t)))).E G = G ((), (s', ((sh', mr'), (((c', v'), (u, x)), t))))
  | [], _, s, sh, mr, c, v, _, h, hs => ⟨s, sh, mr, c, v, h, hs, fun _ => rfl, fun _ _ o => o.resolve_right nofun, fun _ => E_ret _ _ _ _⟩
  | (i, r) :: l, m, s, sh, mr, c, v, f, h, hs => by
    have m0 := m _ (List.mem_cons_self ..)
    obtain ⟨ok, g0⟩ := ho _ m0
    have lv : Live γ (rs s i) r := (hr s f).2 _ m0
    dsimp only at ok g0
    obtain ⟨c1, v1, h1, e1⟩ := dl_read V B S h i (hs i) 0
    obtain ⟨s', sh', mr', c', v', a1, a2, a3, a4, a5⟩ := run_layer hr ho u x pa t l (fun e he => m e (List.mem_cons_of_mem _ he))
      (if r.gate = true ∧ rs s i (γ r) = none then put (rs s) i (put (rs s i) (γ r) (some r)) else rs s)
      (put sh i ((sh i).keep 0 (shares V S u x i 0))) (put mr i { mr i with asked := put (mr i).asked (tr V γ r true) true }) c1 v1
      (from_put γ (hr s f).1 m0) h1 fun j => by
        by_cases k : j = i
        · subst k; rw [put_self]; exact ((hs j).keep 0).1
        · rw [put_ne _ _ k]; exact hs j
    refine ⟨s', sh', mr', c', v', a1, a2, fun j => (a3 j).trans (put_keep Mark.sent mr i (by rfl) j), fun j y o => a4 j y ?_, fun G => ?_⟩
    · by_cases k : j = i
      · subst k
        simp only [put_self, keep_some, and_true]
        rcases o with o | ⟨r', he, rfl⟩
        · refine .inl ?_
          by_cases k' : y = tr V γ r true
          · rw [k', put_self]
          · rw [put_ne _ _ k']; exact o.1
        · rcases List.mem_cons.1 he with e | he
          · cases e; exact .inl (put_self ..)
          · exact .inr ⟨r', he, rfl⟩
      · simp only [put_ne _ _ k]
        exact o.imp_right fun ⟨r', he, e⟩ => ⟨r', (List.mem_cons.1 he).resolve_left fun e => k (congrArg Prod.fst e), e⟩
    · have ok' : B.cor i = false ∧ i ∈ (tr V γ r true).r.W ∧ Below V γ B Q' (tr V γ r true) := ⟨ok.1, ok.2.1, r, true, rfl, ok.2.2⟩
      simp only [asks, E_ask, E_wrap, gtH, gater, if_pos ok, decide_eq_true lv, E_run_map, E_call, quadH, if_pos ok', E_bothL,
        show (tr V γ r true).r.G = [0] from g0, readAll, E_run_bind, e1, Option.isSome_some, if_true, E_ret]
      exact a5 G
theorem total {loc : Loc Pt R (LL Pt L K K) (K × M) K} {Q₂} (hA : Adds S loc Q₂) (hS : S.Hides B.cor) {r : LReq Pt L K M K} (q : Q₂ r)
    (g0 : r.r.G = [0]) {u x} {sh : Pt → Cache K (R → K × M)} (hs : ∀ i, Has (shares V S u x i) (sh i))
    (h0 : ∀ i ∈ honest B.cor r.r.W, (sh i 0).isSome) : msum K (honest B.cor r.r.W) (fun i => loc r i ((sh i).val (z0 K M ∘ fun _ => 0))) +
      knownQ S loc B.cor (fun _ => none) r = r.r.fn fun g => (x, V.cov u g) := by
  obtain ⟨-, -, -, rd, add⟩ := hA r q
  rw [← add (fun g => (x, V.cov u g)) fun _ => z0 K M, msum_split (K := K) r.r.W B.cor]
  congr 1
  · refine msum_congr fun j m => rd j _ _ fun g hg => ?_
    rw [g0] at hg; cases List.mem_singleton.1 hg
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h0 j m)
    simp only [Cache.val, hw, hs j 0 w hw, Option.map_some, Option.getD_some]
  · exact msum_congr fun j m => by simp only [hS.peek (List.mem_filter.1 m).2]; rfl
/-- Collect the messages for two sums, add the pieces of the corrupt members and combine the results by f. -/
noncomputable def bothSums (r r' : LReq Pt L K M K) (f : K → K → K) : Prog (Empty ⊕ ((Pt × LReq Pt L K M K) ⊕ A)) (Empty ⊕ (Option K ⊕ C)) K :=
  inR ((collect r (honest B.cor r.r.W)).bind fun s => (collect r' (honest B.cor r'.r.W)).map fun s' =>
    f (s + knownQ S (locP S co) B.cor (fun _ => none) r) (s' + knownQ S (locP S co) B.cor (fun _ => none) r'))
variable {lab lab' : L} {W W' : List Pt} {y y' : K}
theorem layer_run (hd : d.mass = 1) (hS : S.Hides B.cor) (hA : Adds S (locP S co) (Below V γ B Q'))
    (hr : ∀ s, From (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y')) s →
      From (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y')) (rs s) ∧
      ∀ e ∈ allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y'), Live γ (rs s e.1) e.2)
    (q : Q' (claimSum lab W y) ∧ γ (claimSum lab W y) = 0) (q' : Q' (claimSum lab' W' y') ∧ γ (claimSum lab' W' y') = 0) (ne : y' ≠ y)
    (hb : B.adm [0] (fun v => v 0) ∧ B.adm [0] fun _ => 0) {i i' : Pt} (hi : i ∈ W ∧ B.cor i = false) (hi' : i' ∈ W' ∧ B.cor i' = false)
    {f : K → K → K} (u : U) (x : K) (hf : f (x + V.mul (V.cov u 0) [0 + neg K y]) (x + V.mul (V.cov u 0) [0 + neg K y']) = x)
    (ad : Step (((Cache K (K × M) × Vis (K × M)) × (U × K)) × PadSt Pt (LL Pt L K K) (K × M) K) A C) :
    let lo := both (dl V B S) (paAll K B.cor d)
    let hon := wrap (fun s q => gtH V γ B Q' (rs s) q) (wrap (quadH B.cor (Below V γ B Q')) lo)
    ((asks (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y'))).run hon
      (fun _ _ => none, ((fun _ _ => none, fun _ => {}), (((fun _ => none, fun _ => none), (u, x)), (fun _ _ => 0, fun _ => []))))).E (fun r =>
      ((bothSums B S co (tr V γ (claimSum lab W y) true) (tr V γ (claimSum lab' W' y') true) f).run
        (onAdv gtN (wrap (quadH B.cor (Below V γ B Q')) lo) (onAdv (quadN (K := K) (locP S co)) lo ad)) r.2).E fun z =>
        ((reveal i).run hon z.2).E fun o => ind (decide (o.1 = some z.1))) = 1 := by
  intro lo hon
  have ok : ∀ {lab : L} {W y}, (claimSum lab W y).Ok B := ⟨hb.1, fun c m => by cases List.mem_singleton.1 m; exact hb.2⟩
  obtain ⟨s, sh, mr, c, v, a1, a2, a3, a4, a5⟩ := run_layer V γ B Q' S hr (fun e m => by
    rcases List.mem_append.1 m with m | m <;> obtain ⟨e1, e2, e3⟩ := (mem_allAsk B).1 m <;> rw [e1]
    · exact ⟨⟨e3, e2, q.1, ok⟩, rfl⟩
    · exact ⟨⟨e3, e2, q'.1, ok⟩, rfl⟩) u x (paAll K B.cor d) (fun _ _ => 0, fun _ => []) _ (fun _ m => m) (fun _ _ => none)
    (fun _ _ => none) (fun _ => {}) (fun _ => none) (fun _ => none) nofun ⟨nofun, fun _ => rfl⟩ fun _ => nofun
  have hm : ∀ {W : List Pt} {j}, j ∈ honest B.cor W ↔ j ∈ W ∧ B.cor j = false := mem_honest
  have m1 : ∀ j ∈ honest B.cor W, _ := fun j a =>
    a4 j _ (.inr ⟨_, List.mem_append_left _ ((mem_allAsk B (e := (j, _))).2 ⟨rfl, hm.1 a⟩), rfl⟩)
  have m2 : ∀ j ∈ honest B.cor W', _ := fun j a =>
    a4 j _ (.inr ⟨_, List.mem_append_right _ ((mem_allAsk B (e := (j, _))).2 ⟨rfl, hm.1 a⟩), rfl⟩)
  have b1 : Below V γ B Q' (tr V γ (claimSum lab W y) true) := ⟨_, _, rfl, q.1, ok⟩
  have b2 : Below V γ B Q' (tr V γ (claimSum lab' W' y') true) := ⟨_, _, rfl, q'.1, ok⟩
  have ne' : tr V γ (claimSum lab' W' y') true ≠ tr V γ (claimSum lab W y) true := fun e =>
    ne (congrArg (fun r : LReq Pt L K M K => (r.r.lab.1.chk.map Prod.snd).headD 0) e)
  have t1 := total V B S hA hS b1 rfl a2 fun j a => (m1 j a).2
  have t2 := total V B S hA hS b2 rfl a2 fun j a => (m2 j a).2
  have cz : ∀ r : LReq Pt L K M K, corSum K B.cor (fun _ _ => (0 : K)) r = 0 := fun _ => msum_zero (K := K) _
  simp only [hon, lo, a5, bothSums, E_onAdvR, E_run_bind, E_run_map]
  refine E_collect hd _ ad _ sh _ _ _ mr _ (List.ne_nil_of_mem (hm.2 hi)) ((hA _ b1).2.1.filter _)
    (fun j a => ⟨(m1 j a).1, by rw [a3], List.not_mem_nil, hm.1 a⟩) (fun j w o => .inl (hm.2 ⟨w, o⟩)) _ fun mr1 pd1 f1 f2 => ?_
  refine E_collect hd _ ad _ sh _ _ _ mr1 _ (List.ne_nil_of_mem (hm.2 hi')) ((hA _ b2).2.1.filter _)
    (fun j a => ⟨by rw [(f1 j).1]; exact (m2 j a).1, by rw [(f1 j).2 _ ne', a3], by rw [f2 _ ne']; exact List.not_mem_nil, hm.1 a⟩)
    (fun j w o => .inl (hm.2 ⟨w, o⟩)) _ fun mr2 pd2 _ _ => ?_
  obtain ⟨_, _, -, e⟩ := dl_read V B S a1 i (a2 i) 0
  simp only [reveal, E_ask, E_wrap, gtH, gater, E_run_map, E_call, quadH, E_bothL, e, E_ret, f2 _ ne', cz]
  refine congrArg ind (_root_.decide_eq_true (congrArg some (hf.symm.trans ?_)))
  have z : ∀ a b c : K, a + b = c → c = a - 0 - 0 + b := by grind
  congr 1
  · exact z _ _ _ (t1.trans (by simp only [tr, if_true, q.2]; rfl))
  · exact z _ _ _ (t2.trans (by simp only [tr, if_true, q'.2]; rfl))
theorem covered_one (hD : D.mass = 1) {u : List K} (hu : u ≠ []) {G : (covered V (secret Pt u)).σ → Rat} (h : ∀ m x, G (m, x) = 1) :
    (covered V (secret Pt u)).init.E G = 1 :=
  (E_bind D _ G).trans ((E_congr _ fun m => (E_map (fun s => (m, s)) (secret Pt u).init G).trans (secret_one hu (h m))).trans hD)
/-- **A mask serves one request, on shares.** Under the premises of gateAll_realizes, if the parties do not remember the masks they have used, two conditional sums with the false claims 1 and y reveal the value: every simulator errs by at least 1 − 1/|u|. -/
theorem layer_once_needed (hD : D.mass = 1) (hd : Flat K d) (hL : Linear K B) (hS : S.Hides B.cor) (hV : Bilinear (X := K) V)
    (hC : Covered V γ Q') (hM : MultSets S co Q') (q : Q' (claimSum lab W 1)) (q' : Q' (claimSum lab W y))
    (hb : B.adm [0] (fun v => v 0) ∧ B.adm [0] fun _ => 0) {i : Pt} (hi : i ∈ W ∧ B.cor i = false) (h0 : y ≠ 0) (h1 : y ≠ 1)
    {u : List K} (hn : u.Nodup) (hu : u ≠ []) {δ : Rat} (τ)
    (h : Realizes δ ((forgetful V γ B Q').on (quadEngineAll K (locP S co) B.cor (Below V γ B Q') d
      ((deal S B.cor (B.x0, V.m0)).on (covered V (secret Pt u))))) τ ((gbox B Q').on (secret Pt u))) : 1 - (u.length : Rat)⁻¹ ≤ δ := by
  refine leak h (T := guessIn (asks (allAsk B (claimSum lab W 1) ++ allAsk B (claimSum lab W y)))
    (bothSums B S co (tr V γ (claimSum lab W 1) true) (tr V γ (claimSum lab W y) true) fun s s' => (1 - y)⁻¹ * (s' - y * s)) (reveal i)) ?_
    (gbox_hides B Q' τ hn _ (false_claims B (Field.zero_ne_one (α := K)).symm h0) _ i)
  rw [E_guess, on_init]
  unfold quadEngineAll
  rw [on_init, par_init, on_init]
  refine covered_one V hD hu fun m x => (E_pure _ _).trans ?_
  rw [on_adv, on_adv]
  exact layer_run V γ B Q' S co (rs := fun _ _ _ => none) hd.mass hS (adds_below V γ hL hV hC hM) (fun _ _ => ⟨nofun, fun _ _ _ => nofun⟩)
    ⟨q, List.mem_singleton.1 (hC _ q rfl).1⟩ ⟨q', List.mem_singleton.1 (hC _ q' rfl).1⟩ h1 hb hi hi m x (solve V hV h1 _ x) _
/-- **A mask belongs to one set, on shares.** Under the premises of gateAll_realizes without the last clause of Covered, two sets without a common honest member that use one mask reveal the value under false claims: every simulator errs by at least 1 − 1/|u|. -/
theorem layer_set_needed (hD : D.mass = 1) (hd : Flat K d) (hL : Linear K B) (hS : S.Hides B.cor) (hV : Bilinear (X := K) V)
    (hC : ∀ x, Q' x → x.gate = true → γ x ∈ x.r.G ∧ ∀ v, V.fit (γ x) (errs K x v)) (hM : MultSets S co Q')
    (q : Q' (claimSum lab W 1)) (q' : Q' (claimSum lab' W' y)) (hb : B.adm [0] (fun v => v 0) ∧ B.adm [0] fun _ => 0) {i i' : Pt}
    (hi : i ∈ W ∧ B.cor i = false) (hi' : i' ∈ W' ∧ B.cor i' = false) (hW : ∀ j ∈ W, j ∈ W' → B.cor j = true) (h0 : y ≠ 0) (h1 : y ≠ 1)
    {u : List K} (hn : u.Nodup) (hu : u ≠ []) {δ : Rat} (τ)
    (h : Realizes δ (gateEngineAll V γ S co B Q' ((deal S B.cor (B.x0, V.m0)).on (covered V (secret Pt u)))) τ
      ((gbox B Q').on (secret Pt u))) : 1 - (u.length : Rat)⁻¹ ≤ δ := by
  refine leak h (T := guessIn (asks (allAsk B (claimSum lab W 1) ++ allAsk B (claimSum lab' W' y)))
    (bothSums B S co (tr V γ (claimSum lab W 1) true) (tr V γ (claimSum lab' W' y) true) fun s s' => (1 - y)⁻¹ * (s' - y * s)) (reveal i)) ?_
    (gbox_hides B Q' τ hn _ (false_claims B (Field.zero_ne_one (α := K)).symm h0) _ i)
  rw [E_guess]
  unfold gateEngineAll quadEngineAll
  rw [on_init, on_init, par_init, on_init]
  refine covered_one V hD hu fun m x => (E_pure _ _).trans ?_
  rw [on_adv, on_adv]
  exact layer_run V γ B Q' S co (rs := id) hd.mass hS (fun r ⟨x, b, e, k, o⟩ => adds_below V γ (Q' := (· = x)) hL hV
      (fun _ e g => by subst e; exact ⟨(hC _ k g).1, (hC _ k g).2, fun _ e' _ _ => e' ▸ rfl⟩) (fun _ e => e ▸ hM x k) r ⟨x, b, e, rfl, o⟩)
    (fun s f => ⟨f, apart γ B hW f⟩) ⟨q, List.mem_singleton.1 (hC _ q rfl).1⟩ ⟨q', List.mem_singleton.1 (hC _ q' rfl).1⟩ h1 hb hi hi' m x
    (solve V hV h1 _ x) _
end layer
/-- **One change, on Shamir shares.** Degree f, at most f corrupt parties, a set W of 2f + 1 parties, uniform masks and pads in the field, and two conditional sums on one mask with the false claims 1 and y: the layer realizes conditional sums with error 0, and with no error below 1 − 1/|K| if the parties do not remember the masks they have used. -/
theorem shamir_once {f N n : Nat} {pt : Pt → K} {bad W : List Pt} {cor : Pt → Bool} (p0 : ∀ i, pt i ≠ 0) (pd : ∀ i j, i ≠ j → pt i ≠ pt j)
    (few : bad.length ≤ f) (hc : ∀ j, cor j = true → j ∈ bad) (hW : W.Nodup) (hl : 2 * f + 1 ≤ W.length) (hN : 0 < N) (hn' : 0 < n)
    {D : Dist (Covers K N n)} (hD : Flat K D) {u : List K} (hn : u.Nodup) (hu : ∀ x, x ∈ u) {y : K} (h0 : y ≠ 0) (h1 : y ≠ 1) (lab : L) :
    let S := shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => bad
    let V := fieldCover hD (unif u)
    let B : BoxPar Pt K K := ⟨cor, fun _ => False, Lin K, 0⟩
    let Q' := fun r => r = claimSum lab W 1 ∨ r = claimSum lab W y
    let E := quadEngineAll K (locP S (coM S)) B.cor (Below V (fun _ => 0) B Q') (unif u) ((deal S B.cor (B.x0, V.m0)).on (covered V (secret Pt u)))
    Realizes 0 ((gater V (fun _ => 0) B Q').on E) (gateSimAll V (fun _ => 0) S (coM S) B.cor _ _) ((gbox B Q').on (secret Pt u)) ∧
      ∀ δ τ, Realizes δ ((forgetful V (fun _ => 0) B Q').on E) τ ((gbox B Q').on (secret Pt u)) → 1 - (u.length : Rat)⁻¹ ≤ δ := by
  intro S V B Q' E
  have hS : S.Hides B.cor := shamir_hides (fun i => by have := Field.mul_inv_cancel (p0 i); grind) (fun _ => few) hc
  have hC : Covered V (fun _ => 0) Q' := fieldCover_covered hD _ _ (fun _ => W) fun x q _ => by
    rcases q with rfl | rfl <;> exact ⟨List.mem_singleton.2 rfl, hN, hn', rfl⟩
  have hM : MultSets S (coM S) Q' := shamir_mult (fun i j e _ => ⟨(pt i - pt j)⁻¹, by
    have := Field.mul_inv_cancel (a := pt i - pt j) fun z => pd i j e (by grind); grind⟩) fun x q => by
    rcases q with rfl | rfl <;> exact ⟨hW, 0, fun _ _ => rfl, hl⟩
  obtain ⟨i, hi⟩ : ∃ i, i ∈ W ∧ cor i = false := Classical.byContradiction fun no => by
    have := Comp.Late.len_le (m := bad) hW fun j m => hc j (by cases e : cor j; exact absurd ⟨j, m, e⟩ no; rfl)
    omega
  exact ⟨gateAll_realizes V _ S _ B Q' hD.mass (flat_unif u hn hu) (fun _ x => x) (fun _ _ h => h) hS (fieldCover_bilinear hD _) hC hM _,
    fun δ τ h => layer_once_needed V _ B Q' S _ hD.mass (flat_unif u hn hu) (fun _ _ h => h) hS (fieldCover_bilinear hD _) hC hM
      (.inl rfl) (.inr rfl) ⟨⟨fun _ _ _ => rfl, fun _ _ e => e 0 (List.mem_singleton.2 rfl)⟩,
        ⟨fun _ _ r => by show (0 : K) = 0 + r * 0; grind, fun _ _ _ => rfl⟩⟩ hi h0 h1 hn (List.ne_nil_of_mem (hu 0)) τ h⟩

end Frm.Mut
