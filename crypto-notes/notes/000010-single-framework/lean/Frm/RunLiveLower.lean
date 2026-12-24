import Frm.RunLiveStep
namespace Frm.Live
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run
variable {Pt Pb In Sl X O HX HY A C Q Y σ α β : Type}

def Always (st : Step σ Q Y) (P : Prog Q Y α) (s : σ) (R : α → σ → Prop) : Prop :=
  ∀ F : α × σ → Rat, (∀ a t, R a t → F (a, t) ≤ 0) → (P.run st s).E F ≤ 0
section
variable {st : Step σ Q Y} {P : Prog Q Y α} {s : σ} {R : α → σ → Prop}
theorem Always.ret {x : α} (h : R x s) : Always st (.ret x) s R := fun F e => leL (E_ret _ _ _ _) (e _ _ h)
theorem Always.bind (h : Always st P s R) {f : α → Prog Q Y β} {R'} (hf : ∀ a t, R a t → Always st (f a) t R') :
    Always st (P.bind f) s R' := fun F e => leL (E_run_bind _ _ _ _ _) (h _ fun a t r => hf a t r F e)
theorem always_inv {I : σ → Prop} (h : ∀ s q, I s → Always st (call q) s fun _ => I) (P : Prog Q Y α) :
    ∀ s, I s → Always st P s fun _ => I := by
  induction P with
  | ret x => exact fun _ i => .ret i
  | ask q k ih => exact fun s i => (h s q i).bind ih
  | coin d k ih => exact fun s i F e => leL (E_coin _ _ _ _ _) (E_le_const _ Rat.le_refl fun b _ => ih b s i F e)
end

variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}
/-- The party i has been given the values of all earlier steps of the session of the request r, and the echo on a one-time slot. -/
def Earlier (once : Bool) (b : BSt Pt Pb (Lab Sl In) X O) (i : Pt) (r : Req Pt (Lab Sl In) X O) : Prop :=
  ∀ t, t < r.lab.2.2 → once = true ∨ 0 < t → ∃ r', (i, r') ∈ b.allowed ∧ r'.lab = (r.lab.1, r.lab.2.1, t)
def Same (z z' : RS Γ S) : Prop := z'.1.1.allowed = z.1.1.allowed ∧ z'.1.1.log = z.1.1.log
theorem low_call (z : RS Γ S) (q) : Always (stR Γ B uY S) (call q) z fun a z' => z'.1.1.allowed = z.1.1.allowed ∧
    (z'.1.1.log = z.1.1.log ∨ ∃ i r v, q = .inl (.opn i r) ∧ z'.1.1.log = (i, r, v) :: z.1.1.log) ∧
    ∀ i r v, q = .inl (.get i r) → a = .inl (.val (some v)) → (i, r) ∈ z.1.1.allowed := fun F e => by
  obtain ⟨⟨b, s⟩, τ⟩ := z
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | x
  · rw [E_hon]; simp only [bHon, box, E_run_map]
    exact E_le_const _ Rat.le_refl fun _ _ => e _ _ ⟨rfl, .inl rfl, nofun⟩
  · rw [E_hon]; simp only [bHon, box]; split
    · rw [E_run_map]
      refine E_le_const _ Rat.le_refl fun ⟨⟨y, _⟩, _⟩ _ => e _ _ ⟨rfl, ?_, nofun⟩
      cases y; exact .inl rfl; exact .inr ⟨_, _, _, rfl, rfl⟩
    · rw [E_ret]; exact e _ _ ⟨rfl, .inl rfl, nofun⟩
  · rw [E_hon]; simp only [bHon, box, E_ret]
    refine e _ _ ⟨rfl, .inl rfl, fun _ _ v x y => ?_⟩
    cases x; exact Classical.byContradiction fun n => by simp [n] at y
  · exact leL ((E_call _ _ _ _).trans (E_map _ _ _)) (E_le_const _ Rat.le_refl fun _ _ => e _ _ ⟨rfl, .inl rfl, nofun⟩)
theorem low_infos (i : Pt) : ∀ (l : List Nat) (z : RS Γ S), Always (stR Γ B uY S) (infos i l) z fun _ => Same z
  | [], _ => .ret ⟨rfl, rfl⟩
  | g :: l, z => (low_call z (.inl (.info i g))).bind fun a t ⟨x, y, _⟩ => by
    have y : Same z t := ⟨x, y.resolve_right nofun⟩
    split
    · exact (low_infos i l t).bind fun _ _ w => .ret ⟨w.1.trans y.1, w.2.trans y.2⟩
    · exact .ret y
/-- The new phase and the new entries of the log keep to the order of steps. -/
def Stepped (Γ : Prg Pt Pb In Sl X O HX HY) {S : Src Pt Pb X A C} (i : Pt) (a : Sl) (z : RS Γ S) (y : Phase Pt Pb In Sl X O) (z' : RS Γ S) : Prop :=
  z'.1.1.allowed = z.1.1.allowed ∧ (∀ x ∈ z'.1.1.log, x ∈ z.1.1.log ∨ Earlier Γ.once z.1.1 x.1 x.2.1) ∧ (∀ x ∈ z.1.1.log, x ∈ z'.1.1.log) ∧
    ∀ p m vs r, y = .wait p m vs r → r.lab.1 = a ∧ r.lab.2.1 = m ∧ Earlier Γ.once z.1.1 i r ∧ (r.lab.2.2 = 0 ∨ r.lab.2.2 = vs.length + 1)
theorem low_go {i a p m vs mk f} {z z' : RS Γ S} (s : Same z z') (h : ∀ φ, (mk φ).lab.1 = a ∧ (mk φ).lab.2.1 = m ∧
    Earlier Γ.once z.1.1 i (mk φ) ∧ ((mk φ).lab.2.2 = 0 ∨ (mk φ).lab.2.2 = vs.length + 1)) :
    Always (stR Γ B uY S) (go i p m vs mk f) z' (Stepped Γ i a z) := fun F e => by
  obtain ⟨w, τ⟩ := z'
  rw [go, E_run_bind, E_inR (st := stR Γ B uY S) (s1 := lazy uY) (fun τ => (w, τ)) (fun s q G => E_map _ _ _) f.prog τ]
  refine E_le_const _ Rat.le_refl fun ⟨o, τ'⟩ _ => ?_
  cases o with
  | none => exact leL (E_ret _ _ _ _) (e _ _ ⟨s.1, fun x m => .inl (s.2 ▸ m), fun x m => s.2 ▸ m, nofun⟩)
  | some φ =>
    refine Always.bind (low_call (w, τ') (.inl (.opn i (mk φ)))) (fun _ t ⟨x, y, _⟩ => .ret ⟨x.trans s.1, ?_, ?_, ?_⟩) F e
    · rcases y with y | ⟨_, _, _, q, y⟩
      · exact fun x m => .inl (s.2 ▸ y ▸ m)
      · cases q
        intro x m
        rw [y] at m
        rcases List.mem_cons.1 m with rfl | m
        · exact .inr (h φ).2.2.1
        · exact .inl (s.2 ▸ m)
    · rcases y with y | ⟨_, _, _, _, y⟩
      · exact fun x m => y ▸ s.2 ▸ m
      · exact fun x m => y ▸ List.mem_cons_of_mem _ (s.2 ▸ m)
    · intro _ _ _ _ q; cases q; exact h φ
def PhIn (once : Bool) (b : BSt Pt Pb (Lab Sl In) X O) (i : Pt) (a : Sl) (y : Phase Pt Pb In Sl X O) : Prop :=
  ∀ p m vs r, y = .wait p m vs r → r.lab.1 = a ∧ r.lab.2.1 = m ∧ Earlier once b i r ∧ (r.lab.2.2 = 0 ∨ r.lab.2.2 = vs.length + 1)
theorem low_step (i ap) (q : Act Sl In) {x} {z : RS Γ S} (h : PhIn Γ.once z.1.1 i (nmOf Γ q).1 x) :
    Always (stR Γ B uY S) (pstep Γ P.ok i ap x q) z (Stepped Γ i (nmOf Γ q).1 z) := by
  have stay : ∀ {t y}, Same z t → PhIn Γ.once z.1.1 i (nmOf Γ q).1 y → Always (stR Γ B uY S) (.ret y) t (Stepped Γ i (nmOf Γ q).1 z) :=
    fun s h => .ret ⟨s.1, fun x m => .inl (s.2 ▸ m), fun x m => s.2 ▸ m, h⟩
  cases q with
  | begin a m =>
    cases x with
    | idle =>
      refine (low_infos i _ z).bind fun o t s => ?_
      split
      · next p W _ =>
        split
        · split
          · exact low_go (mk := fun _ => echoR Γ a m W) (f := .ret (some fun _ => Γ.o0)) s fun _ => ⟨rfl, rfl, nofun, .inl rfl⟩
          · next o =>
            rw [advance_go]
            exact low_go s fun _ => ⟨rfl, rfl, fun t l x => x.elim (absurd · o) fun x => absurd l (by simp [req]; omega), .inr rfl⟩
        · exact stay s nofun
      · exact stay s nofun
    | wait p m' vs r => exact stay ⟨rfl, rfl⟩ h
    | done => exact stay ⟨rfl, rfl⟩ h
  | next a m =>
    cases x with
    | idle => exact stay ⟨rfl, rfl⟩ h
    | done => exact stay ⟨rfl, rfl⟩ h
    | wait p m' vs r =>
      refine (low_call z (.inl (.get i r))).bind fun b t ⟨x, y, w⟩ => ?_
      have s : Same z t := ⟨x, y.resolve_right nofun⟩
      split
      · obtain ⟨h1, h2, h3, h4⟩ := h _ _ _ _ rfl
        rw [advance_go]
        refine low_go s fun _ => ⟨rfl, rfl, fun t l o => ?_, .inr rfl⟩
        have l : t ≤ r.lab.2.2 := by simp only [req] at l; split at l <;> simp at l <;> omega
        rcases Nat.lt_or_eq_of_le l with l | rfl
        · obtain ⟨r', a1, a2⟩ := h3 t l o
          exact ⟨r', a1, by rw [a2, h1, h2]; rfl⟩
        · exact ⟨r, w _ _ _ rfl rfl, by rw [← h2]; exact Prod.ext h1 rfl⟩
      · exact stay s h

def Order (Γ : Prg Pt Pb In Sl X O HX HY) (B : BoxPar Pt X O) {S : Src Pt Pb X A C} (s : Run.LS Γ S) : Prop :=
  (∀ x ∈ s.2.1.1.log, Earlier Γ.once s.2.1.1 x.1 x.2.1) ∧ (∀ x ∈ s.2.1.1.allowed, ∀ j ∈ x.2.W, B.cor j = false → s.2.1.1.Asked j x.2) ∧
    ∀ i nm, PhIn Γ.once s.2.1.1 i nm.1 ((s.1 i).ph nm)
theorem Earlier.mono {once} {b b' : BSt Pt Pb (Lab Sl In) X O} {i r} (e : ∀ x ∈ b.allowed, x ∈ b'.allowed) (h : Earlier once b i r) :
    Earlier once b' i r := fun t l o => (h t l o).imp fun _ x => ⟨e _ x.1, x.2⟩
theorem Order.same {ps ps'} {z z' : RS Γ S} (h : Order Γ B (ps, z)) (s : Same z z') (e : ∀ i, (ps' i).ph = (ps i).ph) :
    Order Γ B (ps', z') := by
  obtain ⟨⟨⟨_, _, _⟩, _⟩, _⟩ := z; obtain ⟨⟨⟨_, _, _⟩, _⟩, _⟩ := z'
  obtain ⟨rfl, rfl⟩ := s
  exact ⟨h.1, h.2.1, fun i nm => e i ▸ h.2.2 i nm⟩
theorem order_step (s : Run.LS Γ S) (q) (h : Order Γ B s) :
    Always (σ := Run.LS Γ S) (scheme Γ P uY ((box B).on S)).sys.step (call q) s (fun _ => Order Γ B) := by
  intro F e
  obtain ⟨ps, z⟩ := s
  let R := ((box (L := Lab Sl In) B).on S).par (oracle (HX := HX) uY)
  refine leL (E_call _ _ _ _) ?_
  rcases q with q | ⟨i, x⟩ | q
  · refine leL ((sys_inl ((run Γ P).on R) (ps, z) q F).trans (E_wrap _ (stR Γ B uY S) _ _ _ _)) ?_
    cases q with
    | hash x =>
      obtain ⟨w, τ⟩ := z
      exact leL ((E_run_map (stR Γ B uY S) (inR (call x)) _ _ _).trans (E_inR (st := stR Γ B uY S) (s1 := lazy uY) (fun τ => (w, τ))
        (fun s q G => E_map _ _ _) (call x) τ _)) (E_le_const _ Rat.le_refl fun _ _ => e _ _ h)
    | approve a =>
      refine leL (E_ret _ _ _ _) (e _ _ (h.same ⟨rfl, rfl⟩ fun j => ?_))
      by_cases c : j = a.1
      · subst c; simp only [put_self]
      · simp only [put_ne _ _ c]
    | key i =>
      have : Always (stR Γ B uY S) ((run Γ P).hon ps (.key i)) z fun r t => r.2 = ps ∧ Same z t :=
        (low_call z (.inl (.info i 0))).bind fun a t w => .ret ⟨rfl, w.1, w.2.1.resolve_right nofun⟩
      exact this _ fun r t w => e _ _ (h.same w.2 fun _ => by rw [w.1])
  · refine leL ((sys_inr ((run Γ P).on R) (ps, z) _ F).trans (on_l (run Γ P) R ps z (i, x) _)) ?_
    cases c : P.cor i with
    | true =>
      rw [show (run Γ P).net ps (i, x) = .ret ((), ps) by simp only [run, c]; rfl]
      exact leL (E_ret _ _ _ _) (e _ _ h)
    | false =>
      rw [show (run Γ P).net ps (i, x) = (party Γ P.ok i (ps i) x).map fun t => ((), put ps i t) by simp only [run, c]; rfl, party_eq]
      refine leL ((E_run_map (stR Γ B uY S) _ _ z _).trans (E_run_map (stR Γ B uY S) _ _ z _))
        (low_step i _ x (h.2.2 i _) _ fun y t ⟨w1, w2, w3, w4⟩ => e _ _ ?_)
      have up : ∀ x ∈ z.1.1.allowed, x ∈ t.1.1.allowed := fun x m => w1 ▸ m
      refine ⟨fun x m => ((w2 x m).elim (h.1 x) id).mono up, fun x m j a b => (h.2.1 x (w1 ▸ m) j a b).imp fun _ => w3 _,
        fun j nm p m vs r q => ?_⟩
      suffices PhIn Γ.once z.1.1 j nm.1 ((put ps i { ps i with ph := put (ps i).ph (nmOf Γ x) y } j).ph nm) from
        (this p m vs r q).imp_right (And.imp_right (And.imp_left (Earlier.mono up)))
      by_cases c : j = i
      · subst c; rw [put_self]
        by_cases d : nm = nmOf Γ x
        · subst d; simp only [put_self]; exact w4
        · simp only [put_ne _ _ d]; exact h.2.2 j nm
      · rw [put_ne _ _ c]; exact h.2.2 j nm
  · obtain ⟨⟨b, s⟩, τ⟩ := z
    refine leL ((sys_inr ((run Γ P).on R) _ _ F).trans (on_r (run Γ P) R ps _ q _)) ?_
    rcases q with (n | a) | x
    · refine leL ((padv_l ((box B).on S) (oracle uY) (b, s) τ _ _).trans (on_l (box B) S b s n _)) ?_
      cases n with
      | log => exact leL (E_ret _ _ _ _) (e _ _ h)
      | allow i r =>
        simp only [box]; split
        · next k =>
          have up : ∀ x ∈ b.allowed, x ∈ (i, r) :: b.allowed := fun _ => List.mem_cons_of_mem _
          exact leL (E_ret _ _ _ _) (e _ _ ⟨fun x m => (h.1 x m).mono up, fun x m => (List.mem_cons.1 m).elim (fun e => by subst e; exact k.2) (h.2.1 x),
            fun j nm p m vs r q => (h.2.2 j nm p m vs r q).imp_right (And.imp_right (And.imp_left (Earlier.mono up)))⟩)
        · exact leL (E_ret _ _ _ _) (e _ _ h)
    · exact leL ((padv_l ((box B).on S) (oracle uY) (b, s) τ _ _).trans (on_r (box B) S b s a _))
        (E_le_const _ Rat.le_refl fun _ _ => e _ _ h)
    · exact leL (padv_r ((box B).on S) (oracle uY) (b, s) τ _ _) (E_le_const _ Rat.le_refl fun _ _ => e _ _ h)

/-- **Order of steps.** Under every adversary, a request numbered j of party i follows the deliveries to i of steps 1 to j − 1 and,
on a one-time slot, of the echo; and a delivery follows the same request by all honest members of the set. -/
theorem rounds_needed (T : Prog _ _ α) {y} (u : ((scheme Γ P uY ((box B).on S)).init.bind
      (T.run (scheme Γ P uY ((box B).on S)).sys.step)).Supp y) :
    let b : BSt Pt Pb (Lab Sl In) X O := y.2.2.1.1
    (∀ i r, b.Asked i r → Earlier Γ.once b i r) ∧ ∀ i r, (i, r) ∈ b.allowed → ∀ j ∈ r.W, B.cor j = false → b.Asked j r := by
  have start : ∀ s : S.σ, Order Γ B (fun _ => {}, ((⟨fun _ => none, [], []⟩, s), [])) := fun _ =>
    ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ _ _ _ _ _ m => (nomatch m)⟩
  have : Order Γ B y.2 := Classical.byContradiction fun n => by
    have := eq_zero_of_E_le_zero _ (f := fun y : α × Run.LS Γ S => ind (decide (¬ Order Γ B y.2))) (fun _ => ind_nonneg _)
      (leL ((E_bind _ _ _).trans ((on_init (run Γ P) (((box B).on S).par (oracle uY)) _).trans ((ora_init ((box B).on S) uY _).trans
        (on_init (box B) S _)))) (E_le_const _ Rat.le_refl fun s _ => always_inv order_step T _ (start s) _
          fun _ _ o => by simp [o, ind])) y u
    simp [n, ind] at this
  exact ⟨fun i r ⟨_, m⟩ => this.1 _ m, fun i r m => this.2.1 _ m⟩

end Frm.Live
