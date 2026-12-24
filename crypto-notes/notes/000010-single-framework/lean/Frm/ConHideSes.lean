import Frm.ConHideStep
namespace Frm.Con.Weak
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (w : Flaw)
  (early : Bool) (lam : List Pt → Pt → K) (P : Pol Pt) (D : Dist (Y × (Pt → X))) (uY : List HY) (A : Ros Pt In K Y)

structure Vw (Pt In X Y : Type) where
  σ : Sess Pt In → Rnd Pt X
  c : Cs Pt In Y
  l : Tg Pt In
def At (k : PK Pt Y × (Pt → X)) (v : Vw Pt In X Y) (τ : Table HX HY) (s : List (Appr Pt In) × WS Pt In X Y HX HY) : Prop :=
  ∃ ps, s = ([(A.h, A.m, none)], (ps, ((some k, [A.h]), (v.c, (v.l, τ))))) ∧ ps A.h = ([(A.h, A.m, none)], v.σ)
structure Frame (t : Sess Pt In) (v v' : Vw Pt In X Y) : Prop where
  σ : ∀ u, u ≠ t → v'.σ u = v.σ u
  c : ∀ (n : Nat) e, v.c[n]? = some e → e.lab.2 ≠ t → v'.c[n]? = some e
  l : ∀ x ∈ v.l, x ∈ v'.l
variable {k : PK Pt Y × (Pt → X)} {v v' v'' : Vw Pt In X Y} {τ : Table HX HY}
  {s : List (Appr Pt In) × WS Pt In X Y HX HY}
omit [CommRing K] [Mod K X] [Mod K Y] in
theorem Frame.trans {t} (h : Frame t v v') (g : Frame t v' v'') : Frame t v v'' :=
  ⟨fun u e => (g.σ u e).trans (h.σ u e), fun n e a b => g.c n e (h.c n e a b) b, fun x a => g.l x (h.l x a)⟩
omit [CommRing K] [Mod K X] [Mod K Y] in
theorem held_at : held ((some k, [A.h]) : DS Pt (PK Pt Y) X) A.h = some (k.1, k.2 A.h) := if_pos List.mem_cons_self
def Committed (a : Nat) (r : X) (n : Nat) (v : Vw Pt In X Y) : Prop :=
  v.σ (ses A a) = .com r n ∧ v.c[n]? = some ⟨(A.h, ses A a), S.φ r, false⟩
def Shown (a : Nat) (r : X) (L : Pt → Nat) (d : Y) (v : Vw Pt In X Y) : Prop :=
  v.σ (ses A a) = .shown r L ∧ v.c[L A.h]? = some ⟨(A.h, ses A a), S.φ r, true⟩ ∧ v.c[L A.c]? = some ⟨(A.c, ses A a), d, true⟩ ∧
    (A.h, (ses A a, [A.h, A.c].map L)) ∈ v.l
def Rdy (a : Nat) (r : X) (L : Pt → Nat) (v : Vw Pt In X Y) : Prop :=
  match w with | .noHide => Committed S A a r (L A.h) v | .noBind => Shown S A a r L 0 v
theorem Rdy.frame {a b : Nat} {r L} (ne : a ≠ b) (h : Rdy S w A a r L v) (f : Frame (ses A b) v v') : Rdy S w A a r L v' := by
  have e : ses A a ≠ ses A b := fun c => ne (congrArg Prod.fst c)
  cases w with
  | noHide => exact ⟨(f.σ _ e).trans h.1, f.c _ _ h.2 e⟩
  | noBind => exact ⟨(f.σ _ e).trans h.1, f.c _ _ h.2.1 e, f.c _ _ h.2.2.1 e, f.l _ h.2.2.2⟩

theorem at_hash (hY : uY ≠ []) (h : At A k v τ s) (x) : Always (nS S w early lam P D uY) (hash S x) s fun e t =>
    ∃ r, (lazy uY τ x).Supp r ∧ e = S.chal r.1 ∧ At A k v r.2 t := fun G hG => by
  obtain ⟨ps, rfl, h⟩ := h
  unfold hash nS
  rw [E_ask, Ev.E_note, w_hash]
  refine one_le ?_ fun r hr => ?_
  · unfold lazy; split
    · exact mass_pure _
    · exact (Unif.map_mass _ _).trans (mass_unif hY)
  · dsimp only; rw [E_ret]; exact hG _ _ ⟨r, hr, rfl, ps, rfl, h⟩
theorem at_com (h : At A k v τ s) {q o c'} (e : cA w P v.c q = .pure (o, c')) :
    Always (nS S w early lam P D uY) (com q) s fun r t => r = o ∧ At A k { v with c := c' } τ t := fun G hG => by
  obtain ⟨ps, rfl, h⟩ := h
  unfold com nS
  rw [E_ask, Ev.E_note, w_com, e, E_pure]
  dsimp only; rw [E_ret]; exact hG _ _ ⟨rfl, ps, rfl, h⟩
theorem at_step (hh : P.cor A.h = false) (h : At A k v τ s) {x} {γ : Type} {d : Dist γ} (hd : d.mass = 1) {o : γ → NC X Y}
    {u : γ → Vw Pt In X Y} (e : ∀ G, ((signer S early lam P.ok A.h k.1.1 (k.2 A.h) [(A.h, A.m, none)] v.σ x).run
      (lowH P (id : Y → Y) uY) (v.c, (v.l, τ))).E G = d.E fun g => G ((o g, (u g).σ), ((u g).c, ((u g).l, τ)))) :
    Always (nS S w early lam P D uY) (step A x) s fun r t => ∃ g, r = o g ∧ At A k (u g) τ t := fun G hG => by
  obtain ⟨ps, rfl, h⟩ := h
  unfold step nS
  rw [E_ask, Ev.E_note, w_act S w early lam P D uY ps _ _ x _ hh (held_at A), h, e]
  exact one_le hd fun g _ => by dsimp only; rw [E_ret]; exact hG _ _ ⟨g, rfl, _, rfl, put_self _ _ _⟩

theorem at_one (hh : P.cor A.h = false) (h : At A k v τ s) {x} {o : NC X Y} {σ' c' l'}
    (e : ∀ G, ((signer S early lam P.ok A.h k.1.1 (k.2 A.h) [(A.h, A.m, none)] v.σ x).run
      (lowH P (id : Y → Y) uY) (v.c, (v.l, τ))).E G = G ((o, σ'), (c', (l', τ)))) :
    Always (nS S w early lam P D uY) (step A x) s fun r t => ∃ _ : Unit, r = o ∧ At A k ⟨σ', c', l'⟩ τ t :=
  at_step S w early lam P D uY A hh h (mass_pure ()) (o := fun _ => o) (u := fun _ => ⟨σ', c', l'⟩) fun G =>
    (e G).trans (E_pure () fun _ => G ((o, σ'), (c', (l', τ)))).symm

variable (hA : A.Ok P)
include hA
omit [Mod K Y] in
theorem ne_ch : A.c ≠ A.h := fun e => by have := hA.h; rw [← e, hA.c] at this; cases this
omit [Mod K Y] in
theorem echoed {a L} {l : Tg Pt In} (h : (A.h, (ses A a, [A.h, A.c].map L)) ∈ l) :
    ∀ j ∈ (ses A a).2.1, P.cor j = true ∨ (j, (ses A a, (ses A a).2.1.map L)) ∈ l := fun j hj => by
  rcases List.mem_cons.1 hj with rfl | hj
  · exact .inr h
  · rw [List.mem_singleton.1 hj]; exact .inl hA.c
theorem at_deliver {a r n} (d : Y) (h : At A k v τ s) (hc : Committed S A a r n v) :
    Always (nS S w early lam P D uY) (deliver A a n d) s fun o t => o.1 = .img (S.φ r) ∧
      ∃ v', At A k v' τ t ∧ Frame (ses A a) v v' ∧ Shown S A a r o.2 d v' := by
  have ne := ne_ch P A hA
  have lt : n < v.c.length := (List.getElem?_eq_some_iff.1 hc.2).1
  refine (at_com S w early lam P D uY A h (o := .inl v.c.length) (c' := v.c ++ [⟨(A.c, ses A a), d, true⟩]) (by cases w <;> rfl)).bind ?_
  rintro _ t ⟨rfl, h1⟩
  dsimp only
  generalize hL : (fun j => if j = A.h then n else v.c.length) = L
  have Lh : L A.h = n := by rw [← hL]; exact if_pos rfl
  have Lc : L A.c = v.c.length := by rw [← hL]; exact if_neg ne
  have ch : (v.c ++ [⟨(A.c, ses A a), d, true⟩])[n]? = some ⟨(A.h, ses A a), S.φ r, false⟩ := (List.getElem?_append_left lt).trans hc.2
  refine (at_one S w early lam P D uY A hA.h h1 fun G =>
      g_list S early lam P uY _ _ τ _ _ _ _ _ _ L hc.1 Lh (fun j hj => ?_) G).bind ?_
  · rcases List.mem_cons.1 hj with rfl | hj
    · rw [Lh, ch]; rfl
    · rw [List.mem_singleton.1 hj, Lc]; simp
  rintro _ t ⟨_, rfl, h2⟩
  refine (at_one S w early lam P D uY A hA.h h2 fun G =>
      g_open S early lam P uY _ _ τ _ _ _ _ _ _ (put_self _ _ _) (echoed P A hA List.mem_cons_self) G).map ?_
  rintro _ t ⟨_, rfl, h3⟩
  refine ⟨rfl, _, h3, ⟨fun u e => (put_ne _ _ e).trans (put_ne _ _ e), fun m e he ne => ?_, fun x => List.mem_cons_of_mem _⟩,
    put_self _ _ _, ?_, ?_, List.mem_cons_self⟩
  · have : n ≠ m := fun c => by subst c; rw [hc.2] at he; cases he; exact ne rfl
    dsimp only
    rw [Lh, List.getElem?_modify_ne _ _ this, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]; exact he
  · dsimp only; rw [Lh, List.getElem?_modify_eq, ch]; rfl
  · dsimp only; rw [Lh, Lc, List.getElem?_modify_ne _ _ (by omega)]; simp

theorem at_first (hX : S.uX ≠ []) {a} (h : At A k v τ s) (e : v.σ (ses A a) = .idle) :
    Always (nS S w early lam P D uY) (first A w a) s fun o t =>
      ∃ v' r, At A k v' τ t ∧ Frame (ses A a) v v' ∧ Rdy S w A a r o.2 v' ∧ o.1 = S.φ r := by
  refine (at_step S w early lam P D uY A hA.h h (mass_unif hX) (o := fun _ => .handle v.c.length)
    (u := fun r => ⟨put v.σ (ses A a) (.com r v.c.length), v.c ++ [⟨(A.h, ses A a), S.φ r, false⟩], v.l⟩) fun G =>
      g_begin S early lam P uY _ _ τ _ _ _ _ _ _ ⟨e, hA.ok, List.mem_cons_self, .inl List.mem_cons_self⟩ G).bind ?_
  rintro _ t ⟨r, rfl, h1⟩
  have hc : Committed S A a r v.c.length ⟨put v.σ (ses A a) (.com r v.c.length), v.c ++ [⟨(A.h, ses A a), S.φ r, false⟩], v.l⟩ :=
    ⟨put_self _ _ _, by simp⟩
  have f : Frame (ses A a) v ⟨put v.σ (ses A a) (.com r v.c.length), v.c ++ [⟨(A.h, ses A a), S.φ r, false⟩], v.l⟩ :=
    ⟨fun u e => put_ne _ _ e, fun m e he _ => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1).trans he, fun _ c => c⟩
  cases w with
  | noHide =>
    refine (at_com S _ early lam P D uY A h1 rfl).map ?_
    rintro _ t ⟨rfl, h2⟩
    exact ⟨_, r, h2, f, hc, by simp⟩
  | noBind =>
    refine (at_deliver S _ early lam P D uY A hA 0 h1 hc).map ?_
    rintro o t ⟨e, v', h2, f', sh⟩
    exact ⟨v', r, h2, f.trans f', sh, by rw [e]⟩

theorem at_second {a r L B y} (h : At A k v τ s) (e : Rdy S w A a r L v) (hB : B A.h = S.φ r)
    (hτ : look τ (S.enc k.1.1 (msum K [A.h, A.c] B) A.m) = some y) :
    Always (nS S w early lam P D uY) (second A w a L B) s fun z t =>
      z = r + smul (S.chal y * lam [A.h, A.c] A.h) (k.2 A.h) ∧ ∃ v', At A k v' τ t ∧ Frame (ses A a) v v' := by
  have ne := ne_ch P A hA
  refine Always.bind (R := fun _ t => ∃ v' L', At A k v' τ t ∧ Frame (ses A a) v v' ∧ Shown S A a r L' (B A.c) v') ?_ ?_
  · cases w with
    | noHide => exact (at_deliver S _ early lam P D uY A hA _ h e).map fun o t ⟨_, v', a, b, c⟩ => ⟨v', _, a, b, c⟩
    | noBind =>
      refine (at_com S _ early lam P D uY A h rfl).map ?_
      rintro _ t ⟨-, h1⟩
      have nL : L A.c ≠ L A.h := fun c => by have := e.2.2.1; rw [c, e.2.1] at this; exact ne (congrArg (·.lab.1) (Option.some.inj this)).symm
      refine ⟨_, L, h1, ⟨fun _ _ => rfl, fun m x hx n => ?_, fun _ c => c⟩, e.1, ?_, ?_, e.2.2.2⟩
      · have : L A.c ≠ m := fun c => by subst c; rw [e.2.2.1] at hx; cases hx; exact n rfl
        exact (List.getElem?_modify_ne _ _ this).trans hx
      · exact (List.getElem?_modify_ne _ _ nL).trans e.2.1
      · dsimp only; rw [List.getElem?_modify_eq, e.2.2.1]; simp [hA.c]
  · rintro _ t ⟨v', L', h1, f, sh⟩
    refine (at_one S w early lam P D uY A hA.h h1 fun G =>
      g_resp S early lam P uY _ _ τ _ _ _ _ _ _ sh.1 (echoed P A hA sh.2.2.2) (fun j hj => ?_) hτ G).map ?_
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨_, hB ▸ sh.2.1⟩
      · rw [List.mem_singleton.1 hj]; exact ⟨_, sh.2.2.1⟩
    · rintro _ t ⟨_, rfl, h2⟩
      exact ⟨rfl, _, h2, f.trans ⟨fun u e => put_ne _ _ e, fun _ _ c _ => c, fun _ c => c⟩⟩

end Frm.Con.Weak
