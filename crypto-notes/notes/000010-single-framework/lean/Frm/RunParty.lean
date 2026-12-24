import Frm.RunOpn
namespace Frm.Run
open Skel Skel.Prog Classical
variable {Pt Pb In Sl X O HX HY A C : Type}

theorem bind_assoc {Q A α β γ : Type} (T : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    (T.bind f).bind g = T.bind fun x => (f x).bind g := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
def nmOf (Γ : Prg Pt Pb In Sl X O HX HY) : Act Sl In → Sl × Option In | .begin a m => Γ.name a m | .next a m => Γ.name a m
noncomputable def pstep (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (i : Pt) (ap : List Pt → In → Prop)
    (x : Phase Pt Pb In Sl X O) : Act Sl In → RP Pt Pb In Sl X O HX HY (Phase Pt Pb In Sl X O)
  | .begin a m => match x with
    | .idle => (infos i (Γ.G a)).bind fun o => match o.bind fun p => (Γ.W a p).map (p, ·) with
      | some (p, W) =>
        if ok W ∧ i ∈ W ∧ ap W m then
          (if Γ.once then (opn i (echoR Γ a m W)).map fun _ => .wait p m [] (echoR Γ a m W) else advance Γ i a p W m [])
        else .ret .idle
      | none => .ret .idle
    | x => .ret x
  | .next a _ => match x with
    | .wait p m' vs r => .ask (.inl (.get i r)) fun b => match b with
      | .inl (.val (some v)) => advance Γ i a p r.W m' (if r.lab.2.2 = 0 then [] else vs ++ [v])
      | _ => .ret (.wait p m' vs r)
    | x => .ret x
theorem party_eq (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (i : Pt) (s : PSt Pt Pb In Sl X O) (q : Act Sl In) :
    party Γ ok i s q = (pstep Γ ok i (Approved s.appr i) (s.ph (nmOf Γ q)) q).map fun x => { s with ph := put s.ph (nmOf Γ q) x } := by
  have same : ∀ nm x, s.ph nm = x → (Prog.ret s : RP Pt Pb In Sl X O HX HY _) = (Prog.ret x).map fun x => { s with ph := put s.ph nm x } :=
    fun nm x h => by subst h; show _ = Prog.ret (⟨s.appr, put s.ph nm (s.ph nm)⟩ : PSt Pt Pb In Sl X O); rw [put_id]
  cases q with
  | begin a m =>
    simp only [party, pstep, nmOf]
    cases h : s.ph (Γ.name a m) with
    | idle =>
      simp only [Prog.map, bind_assoc]
      refine congrArg _ (funext fun o => ?_)
      cases o.bind fun p => (Γ.W a p).map (p, ·) with
      | none => exact same _ _ h
      | some y => dsimp only; split; rfl; exact same _ _ h
    | wait p m' vs r => exact same _ _ h
    | done => exact same _ _ h
  | next a m =>
    simp only [party, pstep, nmOf]
    cases h : s.ph (Γ.name a m) with
    | wait p m' vs r =>
      refine congrArg (Prog.ask (Sum.inl (BH.get i r))) (funext fun b => ?_)
      rcases b with (_ | _ | _ | _) | _ <;> first | rfl | exact same _ _ h
    | idle => exact same _ _ h
    | done => exact same _ _ h

variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}
structure Acted (i : Pt) (nm : Sl × Option In) (s : IS Γ S) (y : Phase Pt Pb In Sl X O) (s' : IS Γ S) : Prop where
  core : Core Γ P B.x0 s'.2.1 s'.2.2.2 s'.1
  g : Grow s.2.1 s'.2.1
  ap : s'.2.1.appr = s.2.1.appr
  x : TExt s.2.2.2 s'.2.2.2
  log : s'.1.log = s.1.log ∨ ∃ r v, s'.1.log = (i, r, v) :: s.1.log ∧ nameR Γ r = nm
  ph : PhOk Γ P s'.2.1 s'.2.2.2 s'.1.log i nm y
theorem Acted.after {i nm s s1 x s'} (q : Quiet Γ S s s1) (h : Acted (P := P) (B := B) i nm s1 x s') : Acted (P := P) (B := B) i nm s x s' :=
  ⟨h.core, q.g.trans h.g, h.ap.trans q.ap, q.x.trans h.x, q.t ▸ h.log, h.ph⟩
theorem Quiet.core {s s' : IS Γ S} (q : Quiet Γ S s s') (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1) : Core Γ P B.x0 s'.2.1 s'.2.2.2 s'.1 :=
  q.t ▸ c.mono q.g q.x q.ph

theorem sim_send (hB : B.Reads) {i nm p m vs r} {s : IS Γ S} (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1) (hi : P.cor i = false)
    (w : Waits Γ P s.2.1 s.2.2.2 s.1.log i nm p m vs r) (mine : ∀ r' v, (i, r', v) ∈ s.1.log → nameR Γ r' = nm → r'.lab.2.1 = m) :
    Sim Γ P B uY S ((opn i r).map fun _ => Phase.wait p m vs r) s (Acted (P := P) (B := B) i nm s) := by
  have lab : r.lab.2.1 = m ∧ nameR Γ r = nm := by
    obtain ⟨a, rfl, -, ⟨-, e, -⟩ | ⟨⟨e, -⟩, -⟩⟩ := w
    · rw [e]; exact ⟨rfl, rfl⟩
    · rw [nameR, e]; exact ⟨rfl, rfl⟩
  refine Sim.map ((sim_opn hB c hi w mine).imp fun _ s' h => ⟨h.core, h.g, h.ap, h.x, h.log.imp id fun ⟨v, e⟩ => ⟨r, v, e, lab.2⟩,
    w.mono h.g h.x fun y m => ?_, fun r' v m' n => ?_⟩)
  · rcases h.log with e | ⟨_, e⟩ <;> rw [e]; exact m; exact List.mem_cons_of_mem _ m
  · rcases h.log with e | ⟨_, e⟩ <;> rw [e] at m'
    · exact mine _ _ m' n
    · rcases List.mem_cons.1 m' with z | z
      · cases z; exact lab.1
      · exact mine _ _ z n
theorem sim_advance (hB : B.Reads) {i a p W m vs} {s : IS Γ S} (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1) (hi : P.cor i = false)
    (k : Ctx Γ P s.2.1 i a p W m) (ec : Echoed Γ P s.1.log a W m) (pr : Pre Γ s.2.1 a m vs)
    (mine : ∀ r' v, (i, r', v) ∈ s.1.log → nameR Γ r' = Γ.name a m → r'.lab.2.1 = m) :
    Sim Γ P B uY S (advance Γ i a p W m vs) s (Acted (P := P) (B := B) i (Γ.name a m) s) :=
  (sim_hp _ s).bind fun o _ ⟨q, d⟩ => match o, d with
    | none, _ => Sim.ret (Acted.after q ⟨q.core c, Grow.refl, rfl, TExt.refl _, .inl rfl, trivial⟩)
    | some _, d => (sim_send hB (q.core c) hi ⟨a, rfl, k.mono q.g, .inr ⟨⟨rfl, rfl, rfl, d⟩, q.t ▸ ec, pr.mono q.g⟩⟩
        (q.t ▸ mine)).imp fun _ _ h => h.after q

theorem sim_pstep (hB : B.Reads) {i x} (q : Act Sl In) {s : IS Γ S} (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1) (hi : P.cor i = false)
    (h : PhOk Γ P s.2.1 s.2.2.2 s.1.log i (nmOf Γ q) x) :
    Sim Γ P B uY S (pstep Γ P.ok i (Approved s.2.1.appr i) x q) s (Acted (P := P) (B := B) i (nmOf Γ q) s) := by
  have stay : ∀ s', Quiet Γ S s s' → Acted (P := P) (B := B) i (nmOf Γ q) s x s' := fun s' k =>
    ⟨k.core c, k.g, k.ap, k.x, .inl (by rw [k.t]), by rw [k.t]; exact h.mono k.g k.x (fun _ h => h) fun _ _ h _ => h⟩
  cases q with
  | begin a m =>
    cases x with
    | wait p m' vs r => exact Sim.ret (stay _ (Quiet.refl _))
    | done => exact Sim.ret (stay _ (Quiet.refl _))
    | idle =>
      refine (sim_infos i _ s).bind fun o s' ⟨k, ho⟩ => ?_
      cases o with
      | none => exact Sim.ret (stay _ k)
      | some p =>
        cases w : Γ.W a p with
        | none => simp only [Option.bind, w, Option.map]; exact Sim.ret (stay _ k)
        | some W =>
          simp only [Option.bind, w, Option.map]
          split
          · next t =>
            have cx : Ctx Γ P s'.2.1 i a p W m := ⟨(ho p rfl).1, w, t.1, t.2.1, k.ap ▸ t.2.2, (ho p rfl).2⟩
            have mine : ∀ r' v, (i, r', v) ∈ s'.1.log → nameR Γ r' = Γ.name a m → r'.lab.2.1 = m :=
              fun r' v y n => absurd n (h r' v (k.t ▸ y))
            split
            · next o => exact (sim_send hB (k.core c) hi ⟨a, rfl, cx, .inl ⟨o, rfl, rfl⟩⟩ mine).imp fun _ _ h => h.after k
            · next o => exact (sim_advance hB (k.core c) hi cx (fun o' => absurd o' o) (.inl rfl) mine).imp fun _ _ h => h.after k
          · exact Sim.ret (stay _ k)
  | next a m =>
    cases x with
    | idle => exact Sim.ret (stay _ (Quiet.refl _))
    | done => exact Sim.ret (stay _ (Quiet.refl _))
    | wait p m' vs r =>
      refine Sim.ask (sim_get i r s c) fun b s' ⟨e, o, eb, ho⟩ => ?_
      subst e eb
      cases o with
      | none => exact Sim.ret (stay _ (Quiet.refl _))
      | some v =>
        obtain ⟨⟨a', n, cx, w⟩, mine⟩ := h
        obtain rfl : a = a' := name_fst n
        obtain ⟨mem, all⟩ := ho v rfl
        show Sim _ _ _ _ _ (advance ..) _ (Acted i (Γ.name a m) _)
        have n' : Γ.name a m = Γ.name a m' := n
        rw [n']
        refine sim_advance hB c hi cx ?_ ?_ (n' ▸ mine)
        · rcases w with ⟨o, er, -⟩ | ⟨-, ec, -⟩
          · intro _ j hj y
            obtain ⟨v', z⟩ := all j hj y
            obtain ⟨_, _, ev, _⟩ := c.entry _ z
            have : v' = Γ.o0 := ev.trans (by dsimp only; rw [er]; rfl)
            rw [← er, ← this]; exact z
          · exact ec
        · rcases w with ⟨o, er, -⟩ | ⟨⟨lab, -⟩, -, pr⟩
          · rw [if_pos (by rw [er]; rfl)]; exact .inl rfl
          · rw [if_neg (by rw [lab]; simp)]
            obtain ⟨_, _, _, ⟨-, er⟩ | ⟨V, k, l3, hp, hv, -⟩⟩ := c.entry _ mem
            · have := congrArg (·.lab.2.2) er; dsimp only [echoR] at this; rw [lab] at this; cases this
            · dsimp only [nameR] at l3 hp hv; rw [lab] at l3 hp
              obtain rfl : vs.length = k := Nat.succ.inj l3
              have pre : vs <+: V := pr.elim (fun z => z ▸ List.nil_prefix) fun ⟨_, x, y⟩ => by cases hp.symm.trans x; exact y
              refine .inr ⟨V, hp, ?_⟩
              obtain ⟨u, rfl⟩ := pre
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hv
              cases u with
              | nil => cases hv
              | cons y u => cases hv; exact ⟨u, by simp⟩

end Frm.Run
