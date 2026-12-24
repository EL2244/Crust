import Frm.RunLiveMain
import Frm.AdVBox
namespace Frm.Live
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run Frm.Ad
variable {Pt Pb In Sl X O HX HY A C A' C' L α β γ : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C} {a : Sl} {m : In}
  {W V : List Pt}

theorem E_src (U : Prog A C α) (ps b s τ F) : ((inR (inR (inL (inR U)))).run (sy Γ P B uY S) (ps, ((b, s), τ))).E F =
    (U.run S.adv s).E fun r => F (r.1, (ps, ((b, r.2), τ))) := by
  let R₁ := (vbox (L := Lab Sl In) B).on S
  let R₂ := R₁.par (oracle (HX := HX) uY)
  exact (run_inR ((run Γ P).on R₂) _ _ F).trans ((E_inR (st := ((run Γ P).on R₂).adv) (s1 := R₂.adv) (fun z => (ps, z))
    (on_r (run Γ P) R₂ ps) _ ((b, s), τ) F).trans ((E_inL (st := R₂.adv) (s1 := R₁.adv) (fun z => (z, τ))
    (fun z => padv_l R₁ (oracle uY) z τ) _ (b, s) _).trans (E_inR (st := R₁.adv) (s1 := S.adv) (fun z => (b, z))
    (on_r (vbox B) S b) U s _)))
theorem sure_approve {o} (ho : o = none ∨ o = some W) : ∀ (l : List Pt) (s : Run.LS Γ S),
    Sure (sy Γ P B uY S) (each (fun i => call (.inl (.approve (i, m, o)))) l) s fun _ t => t.2 = s.2 ∧ ∀ i, (t.1 i).ph = (s.1 i).ph ∧
      (i ∈ l ∨ Approved (s.1 i).appr i W m → Approved (t.1 i).appr i W m)
  | [], _ => .ret ⟨rfl, fun _ => ⟨rfl, fun x => x.elim nofun id⟩⟩
  | i :: l, (ps, z) => fun F k e => by
    have s1 : ∀ G, (sy Γ P B uY S (ps, z) (.inl (.approve (i, m, o)))).E G =
        G (.inl .unit, (put ps i { ps i with appr := (i, m, o) :: (ps i).appr }, z)) := fun G =>
      (sys_inl ((run Γ P).on (((vbox B).on S).par (oracle uY))) (ps, z) _ G).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _))
    rw [each, E_run_bind, E_call, s1]
    refine Sure.map ((sure_approve ho l _).imp fun _ t ⟨y1, y2⟩ => ⟨y1, fun j => ?_⟩) F k e
    by_cases c : j = i
    · subst c
      refine ⟨(y2 j).1.trans (by simp only [put_self]), fun _ => (y2 j).2 (.inr ?_)⟩
      simp only [put_self]
      rcases ho with rfl | rfl
      · exact .inl List.mem_cons_self
      · exact .inr List.mem_cons_self
    · have := y2 j
      simp only [put_ne _ _ c] at this
      exact ⟨this.1, fun x => this.2 (x.imp_left fun x => (List.mem_cons.1 x).resolve_left c)⟩

theorem E_hash (U : Prog HX HY α) (ps w) (g : α → Rat) : ∀ τ, ((viaHash U).run (sy Γ P B uY S) (ps, (w, τ))).E (fun r => g r.1) =
    (U.run (lazy uY) τ).E fun r => g r.1 := by
  have s1 : ∀ τ x G, (sy Γ P B uY S (ps, (w, τ)) (.inl (.hash x))).E G = (lazy uY τ x).E fun r => G (.inl (.y r.1), (ps, (w, r.2))) :=
    fun τ x G => (sys_inl ((run Γ P).on (((vbox B).on S).par (oracle uY))) (ps, (w, τ)) _ G).trans
      ((E_wrap _ (stR Γ B uY S) _ _ _ _).trans ((E_run_map (stR Γ B uY S) (inR (call x)) _ _ _).trans
        ((E_inR (st := stR Γ B uY S) (s1 := lazy uY) (fun τ => (w, τ)) (fun s q G => E_map _ _ _) (call x) τ _).trans (E_call _ _ _ _))))
  induction U with
  | ret x => exact fun τ => (E_ret _ _ _ _).trans (E_ret (lazy uY) x τ fun r => g r.1).symm
  | ask x k ih => intro τ; rw [viaHash, E_ask, E_ask, s1]; exact E_congr _ fun r => ih r.1 r.2
  | coin d k ih => intro τ; rw [viaHash, E_coin, E_coin]; exact E_congr _ fun b => ih b τ
theorem honest_run {U : Prog A C α} {D : Dist β} {out rec} (h : Ready Γ P B S U a m D out rec W V) {d : Nat}
    {o} (ho : o = none ∨ o = some W) (K : α → List (List (Option O)) → Prog HX HY γ)
    (hd : ∀ y (g : γ → Rat), Blind Γ uY a m (rec y) d fun l τ => ((K (out y) l).run (lazy uY) τ).E fun r => g r.1) :
    Eqv ((honestRun U Γ.once V o a m d K).out (scheme Γ P uY ((vbox B).on S)).sys) (law Γ uY D rec V a m d fun y => K (out y)) := fun g => by
  obtain ⟨f, e, h⟩ := h
  rw [E_out, law, E_bind]
  refine (on_init (run Γ P) (((vbox B).on S).par (oracle uY)) _).trans ((ora_init ((vbox B).on S) uY _).trans
    ((on_init (vbox B) S _).trans ((E_congr _ fun s => (E_run_bind (sy Γ P B uY S) _ _ _ _).trans (E_src U _ _ s _ _)).trans
    ((E_bind S.init (U.run S.adv) _).symm.trans ((e _).trans ((E_map _ _ _).trans (E_congr_supp fun r u => ?_)))))))
  obtain ⟨H, I, i, k⟩ := h r u
  refine (E_run_bind (sy Γ P B uY S) _ _ _ _).trans (sure_approve ho V _ _ _ fun _ ⟨ps, _⟩ ⟨y1, y2⟩ => ?_)
  cases y1
  have n : New Γ a m (rec r) W V ps ⟨fun _ => none, [], []⟩ :=
    ⟨fun _ _ _ x => (nomatch x), fun j q => ⟨congrFun (y2 j).1 _, (y2 j).2 (.inl q), fun _ ⟨_, x⟩ => (nomatch x)⟩⟩
  rw [E_map, E_run_bind (lazy uY)]
  refine (E_run_bind (sy Γ P B uY S) _ _ _ _).trans ((E_congr _ fun x : _ × Run.LS Γ S =>
    E_hash (K (out r) x.1) x.2.1 x.2.2.1 g x.2.2.2).trans ?_)
  exact E_session H k (hd r g) n i []
/-- Completeness for a program whose step after d values may call H, if the computation K does not see these calls. -/
theorem complete_blind {δ : Rat} {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {ρ} (c : Complete δ B S R ρ) {U : Prog A C α}
    {D : Dist β} {out rec} (h : Ready Γ P B S U a m D out rec W V) {d : Nat} {o} (ho : o = none ∨ o = some W)
    (K : α → List (List (Option O)) → Prog HX HY γ)
    (hd : ∀ y (g : γ → Rat), Blind Γ uY a m (rec y) d fun l τ => ((K (out y) l).run (lazy uY) τ).E fun r => g r.1) :
    Close δ (law Γ uY D rec V a m d fun y => K (out y))
      ((((ρ.left HX HY).right _ _).absorb (honestRun U Γ.once V o a m d K)).out (scheme Γ P uY R).sys) :=
  (((Realizes.parL c (oracle uY)).under (run Γ P)) _ _).congr (honest_run h ho K hd) (out_absorb _ _ _)

/-- **Completeness on any complete layer.** With the relay ρ inside, the network that delivers gets from the protocol on R what
one machine computes on the records, up to δ, for a program of depth d. -/
theorem complete {δ : Rat} {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {ρ} (c : Complete δ B S R ρ) {U : Prog A C α} {D : Dist β}
    {out rec} (h : Ready Γ P B S U a m D out rec W V) {d : Nat} (hd : ∀ p vs, d ≤ vs.length → Γ.next a p m vs = .ret none) {o}
    (ho : o = none ∨ o = some W) (K : α → List (List (Option O)) → Prog HX HY γ) :
    Close δ (law Γ uY D rec V a m d fun y => K (out y))
      ((((ρ.left HX HY).right _ _).absorb (honestRun U Γ.once V o a m d K)).out (scheme Γ P uY R).sys) :=
  complete_blind c h ho K fun _ _ vs e _ _ => by rw [hd _ vs (Nat.le_of_eq e.symm)]; exact E_ret _ _ _ _

/-- The relay on F_open: it reads the log, and takes a value from it once all honest members have asked. -/
noncomputable def relay (cor : Pt → Bool) (L X O A C : Type) :
    Simu (VN Pt L X O ⊕ A) (VD Pt L X O ⊕ C) (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) :=
  ⟨Unit, (), fun _ q => match q with
    | .inl n => .ask (.inl .log) fun b => match b, n with
      | .inl (.log l), .log => .ret (.inl (.log (l.map fun x => (x.1, x.2.1))), ())
      | .inl (.log l), .allow i r => if (∃ v, (i, r, v) ∈ l) ∧ All cor l r then .ask (.inl (.allow i r)) fun _ => .ret (.inl (.bit true), ())
          else .ret (.inl (.bit false), ())
      | .inl (.log l), .look r => .ret (.inl (.val (if All cor l r then pick l r else none)), ())
      | _, _ => Prog.fail
    | .inr a => (inR (call a)).map fun c => (.inr c, ())⟩
/-- F_open is complete. -/
theorem box_complete (hB : B.Reads) (S : Src Pt Pb X A C) : Complete 0 B S ((box (L := L) B).on S) (relay B.cor L X O A C) := by
  refine Le.of_sim (R := (vbox B).on S) (R' := (relay B.cor L X O A C).on ((box B).on S)) (fun s s' => s'.2 = s ∧ Good B s.1)
    (fun f f' h _ => ?_) (fun ⟨b, σ⟩ ⟨u, _, _⟩ q ⟨e, g⟩ f f' k _ => ?_) fun ⟨b, σ⟩ ⟨u, _, _⟩ q ⟨e, g⟩ f f' k _ => ?_
  · exact le2 (on_init _ _ _) ((E_map _ _ _).trans (on_init _ _ _)) (E_mono _ fun σ => h _ _ ⟨rfl, nofun⟩)
  · cases e
    refine le2 (E_wrap _ _ _ _ _ _) ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) ?_
    cases q with
    | info i n => simp only [vbox, box, E_run_map, E_read1]; exact E_mono _ fun r => k _ _ _ ⟨rfl, good_ext B hB g (rd_ext _ _ _)⟩
    | get i r => simp only [vbox, box, E_ret]; exact k _ _ _ ⟨rfl, g⟩
    | opn i r =>
      simp only [vbox, box]
      split
      · next t =>
        rw [E_run_map, E_run_map]
        refine all_supp S i _ _ _ _ _ fun y c' σ' x all => k _ _ _ ⟨rfl, ?_⟩
        have g := good_ext B hB g x
        cases y
        · exact g
        · intro z m
          rcases List.mem_cons.1 m with rfl | m
          · exact ⟨t.2.2.2, all rfl, rfl⟩
          · exact g z m
      · rw [E_ret, E_ret]; exact k _ _ _ ⟨rfl, g⟩
  · cases e
    refine leR (E_wrap (relay B.cor L X O A C).step ((box B).on S).adv u (b, σ) q f').symm ?_
    generalize w : ((box (L := L) B).on S).adv = st
    have e1 : ∀ G, (st (b, σ) (.inl .log)).E G = G (.inl (.log b.log), (b, σ)) := fun G =>
      w ▸ (on_l (box B) S b σ _ G).trans (E_ret _ _ _ _)
    have e2 : ∀ i r G, b.Asked i r ∧ All B.cor b.log r → (st (b, σ) (.inl (.allow i r))).E G =
        G (.inl (.bit true), ({ b with allowed := (i, r) :: b.allowed }, σ)) := fun i r G x => by
      refine w ▸ (on_l (box B) S b σ _ G).trans ?_
      simp only [box]; rw [if_pos ⟨x.1, x.2.1⟩]; exact E_ret _ _ _ _
    have e3 : ∀ x G, (st (b, σ) (.inr x)).E G = (S.adv σ x).E fun r => G (.inr r.1, (b, r.2)) := fun x G => w ▸ on_r (box B) S b σ x G
    cases q with
    | inr x =>
      refine leL (on_r (vbox B) S b σ x f) ?_
      simp only [relay, E_run_map, inR, call, E_ask, E_ret, e3]
      exact E_mono _ fun r => k _ (b, r.2) ((), (b, r.2)) ⟨rfl, g⟩
    | inl n =>
      refine leL (on_l (vbox B) S b σ n f) ?_
      simp only [relay, E_ask, e1]
      cases n with
      | log => simp only [vbox, E_ret]; exact k _ _ _ ⟨rfl, g⟩
      | look r =>
        simp only [vbox, E_ret]
        split
        · next x => rw [pick_eq B g x]; exact k _ _ _ ⟨rfl, g⟩
        · exact k _ _ _ ⟨rfl, g⟩
      | allow i r =>
        simp only [vbox]
        by_cases x : b.Asked i r ∧ All B.cor b.log r
        · rw [if_pos x, if_pos (show (∃ v, (i, r, v) ∈ b.log) ∧ _ from x), E_ask, e2 i r _ x, E_ret, E_ret]; exact k _ _ _ ⟨rfl, g⟩
        · rw [if_neg x, if_neg (show ¬ ((∃ v, (i, r, v) ∈ b.log) ∧ _) from x), E_ret, E_ret]; exact k _ _ _ ⟨rfl, g⟩

/-- **Completeness over F_open**, with error 0. -/
theorem complete_box {U : Prog A C α} {D : Dist β} {out rec} (hB : B.Reads) (h : Ready Γ P B S U a m D out rec W V) {d : Nat}
    (hd : ∀ p vs, d ≤ vs.length → Γ.next a p m vs = .ret none) {o} (ho : o = none ∨ o = some W)
    (K : α → List (List (Option O)) → Prog HX HY γ) :
    Close 0 (law Γ uY D rec V a m d fun y => K (out y)) (((((relay B.cor _ X O A C).left HX HY).right _ _).absorb
      (honestRun U Γ.once V o a m d K)).out (scheme Γ P uY ((box B).on S)).sys) := complete (box_complete hB S) h hd ho K

/-- One for a delivery to the party i. -/
noncomputable def toParty (i : Pt) : NQ Pt In Sl X O HX A → Nat
  | .inr (.inr (.inl (.inl (.allow j _)))) => if j = i then 1 else 0
  | _ => 0
theorem layer_budget (c) (q) : Budget c (layer q : NP Pt Pb In Sl X O HX HY A C _) (c (.inr (.inr (.inl (.inl q))))) :=
  ⟨Nat.le_refl _, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
theorem each_budget {Q Y : Type} {c : Q → Nat} {f : Pt → Prog Q Y α} {i : Pt} {k : Nat} (h : ∀ j, Budget c (f j) (if j = i then k else 0)) :
    ∀ l : List Pt, l.Nodup → Budget c (each f l) (if i ∈ l then k else 0)
  | [], _ => trivial
  | j :: l, n => (Prog.Budget.bind (h j) fun _ => budget_map (each_budget h l (List.nodup_cons.1 n).2) _).mono (by
      by_cases e : j = i
      · subst e; simp [(List.nodup_cons.1 n).1]
      · simp [e, Ne.symm e])
theorem rounds_budget (i : Pt) (n : V.Nodup) : ∀ k j, Budget (toParty i) (rounds V a m k j : NP Pt Pb In Sl X O HX HY A C _) k
  | 0, _ => trivial
  | k + 1, j => by
    have d : ∀ x, Budget (toParty i) (deliver a m j x : NP Pt Pb In Sl X O HX HY A C _) (if x = i then 1 else 0) := fun x =>
      (Prog.Budget.bind (layer_budget _ .log) fun y => by
        split
        · split
          · exact Prog.Budget.bind (m := 0) (layer_budget _ _) fun _ => Prog.Budget.bind (m := 0) (layer_budget _ (.look _)) fun _ =>
              budget_map (P := act x _) ⟨Nat.le_refl _, fun _ => trivial⟩ _
          · trivial
        · exact budget_fail _ _).mono (Nat.le_of_eq (Nat.zero_add _))
    exact (Prog.Budget.bind (each_budget d V n) fun _ => budget_map (rounds_budget i n k (j + 1)) _).mono (by split <;> omega)
/-- **A bound on the deliveries** to each party: at most d + 1 on a one-time slot and d on a reusable one. -/
theorem session_budget (i : Pt) (n : V.Nodup) (once : Bool) (d : Nat) :
    Budget (toParty i) (session once V a m d : NP Pt Pb In Sl X O HX HY A C _) (if once then d + 1 else d) :=
  (Prog.Budget.bind (m := if once then d + 1 else d) (each_budget (f := (act · (.begin a m))) (i := i) (k := 0)
    (fun j => ⟨Nat.zero_le _, fun _ => trivial⟩) V n) fun _ => by
    cases once <;> exact rounds_budget i n _ _).mono (by simp)

end Frm.Live
