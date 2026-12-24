import Adaptive.USureA
import Adaptive.URedDef
import Adaptive.JTop
import Moulin.UCoins
import Model.TheoremC
/-! From refinement to sound reports, under adaptive corruption. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.SKC Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size} {ν : Nat} {γ : Rat} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big}

theorem step_whos (w : World Lang.Store) (c : Cmd XQ) :
    LazyTools.Rets (fun r => ∀ P ∈ w.procs, ∃ Q ∈ r.2.procs, Q.who = P.who) (stepP code W E pad w c) := by
  have z : ∀ P ∈ w.procs, ∃ Q ∈ w.procs, Q.who = P.who := fun P m => ⟨P, m, rfl⟩
  have a : ∀ l, ∀ P ∈ w.procs, ∃ Q ∈ w.procs ++ l, Q.who = P.who := fun _ P m => ⟨P, List.mem_append_left _ m, rfl⟩
  cases c with
  | make p => simp only [stepP]; split; exact fun _ _ => LazyTools.rets_map _ fun _ => z; exact z
  | xof p => exact Blk.rets_onto _ (show LazyTools.Rets _ (step (codeMachine code) W w (.xof p)) from fun _ => z)
  | claim p ek => refine Blk.rets_onto _ ?_; simp only [step, LazyTools.Rets]; split <;> exact z
  | copy n kg => exact Blk.rets_onto _ (show LazyTools.Rets _ (step (codeMachine code) W w (.copy n kg)) from a _)
  | hear p inp => refine Blk.rets_onto _ ?_; simp only [step]; split; exact LazyTools.rets_map _ fun _ => z; exact z
  | start p e other y u inp coins =>
    refine Blk.rets_onto _ ?_
    simp only [step]
    split
    · split; exact LazyTools.rets_map _ fun _ => a _; exact z
    · exact z
  | call n e inp msg =>
    refine Blk.rets_onto _ ?_
    simp only [step]
    split
    · next R hR =>
      split
      · refine LazyTools.rets_map _ fun _ P m => ?_
        obtain ⟨j, hj⟩ := List.getElem?_of_mem m
        by_cases q : n = j
        · subst q
          cases hR.symm.trans hj
          exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self (st_lt_of_get hR)), by split <;> rfl⟩
        · exact ⟨P, List.mem_of_getElem? ((List.getElem?_set_ne q).trans hj), rfl⟩
      · exact z
    · exact z
theorem Fixed.shed {w : World Lang.Store} {P : Proc Lang.Store} (p : Id) (a : Fixed W w P) (h : ∃ Q ∈ w.procs, Q.who = P.who) : Fixed W (w.shed p) P := by
  rcases shed_self w p with ⟨-, -, c⟩ | ⟨e, -⟩
  · obtain ⟨Q, m, e⟩ := h
    have q : (fun i => (w.shed p).ek (P.who.1, i)) = fun i => w.ek (P.who.1, i) :=
      funext fun i => (shed_ne fun k => (c Q m).1 (by rw [e]; exact congrArg (·.1) k)).1
    exact ⟨a.1, fun g => by rw [World.comDescr, q]; exact a.2 g⟩
  · rw [e]; exact a
/-- The record in the model; a party with a disk has a stored share, and one with a record a process. -/
def Noted (code : Entry → Lang.Proc) (Ω : Pt → Big) (W : Num → Com) (w : World Lang.Store) (l : List (Past Lang.Store)) (s : Shadow) (t : RWorld K) : Prop :=
  Extra code W Ω s.keys t l ∧ Fix W w l ∧ (∀ p, Honest W p → ∀ d ∈ t.disk (party p), ∃ y ∈ w.files, y.1 = p) ∧
    ∀ v ∈ l, ∃ Q ∈ w.procs, Q.who = v.P.who
theorem beside_noted (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {L : Lim} :
    Beside code room Rep E pad Ω L (fun w t c r => note w c r ++ t) (Noted code Ω) ∧ Noted code Ω W (start _) [] .init {} := by
  refine ⟨⟨fun h i hu g1 g2 h' => ⟨extra_step hR hE hp h i.1 _ hu g1 g2, fix_step h i.2.1 _ g1, fun p q d m => ?_, fun v m => ?_⟩,
    fun ⟨x, f, o, r⟩ _ _ n _ => ?_, fun ⟨x, f, o, r⟩ => ?_⟩, ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, ⟨nofun, nofun⟩, nofun, nofun⟩
  · obtain ⟨y, my⟩ := List.exists_mem_of_length_pos ((h'.disk p q).1 ▸ List.length_pos_of_mem m)
    exact ⟨_, h'.files.1 ▸ List.mem_map_of_mem (List.mem_filter.1 my).1, of_decide_eq_true (List.mem_filter.1 my).2⟩
  · have k := rets_gives (step_whos ..) g1
    rcases List.mem_append.1 m with m | m
    · unfold note at m
      split at m
      · obtain ⟨P, m', rfl⟩ := List.mem_map.1 m
        exact k P (List.mem_of_getElem? (Option.mem_toList.1 m'))
      · cases m
    · obtain ⟨Q, a, e⟩ := i.2.2.2 v m
      exact e ▸ k Q a
  · have k := fun i q d m => honest_corruption.2 ⟨q, fun e => let ⟨y, a, c⟩ := o i q d m; n y a (c.trans e)⟩
    exact ⟨⟨x.filed, fun v m y pk r => let ⟨q, nm, ky, a1, a2, a3, d, a4, a5⟩ := x.reports v m y pk r; ⟨k _ q d a4, nm, ky, a1, a2, a3, d, a4, a5⟩,
      x.made, x.wrote, fun p d m => let ⟨i, q, e⟩ := x.own p d m; ⟨i, k i q d (e ▸ m), e⟩, x.keys⟩, f, fun i q => o i (honest_corruption.1 q).1, r⟩
  · refine ⟨x, ⟨fun P m => ?_, fun v m => (f.2 v m).shed _ (r v m)⟩, by rw [(shed_rest ..).1]; exact o, by rw [(shed_rest ..).2.1]; exact r⟩
    rw [(shed_rest ..).2.1] at m
    exact (f.1 P m).shed _ ⟨P, m, rfl⟩
theorem end_bit {β : Type} {fin : EndA K β} {o : β} {z : ZA K} {b : BK} {c p : Prop} {_ : Decidable c} {_ : Decidable p} (e : fin E o z.U z.s = .ret (decide p))
    (h : c → ¬ Coll b.1.ro → BorneA z.U z.s ∧ p) :
    ind (decide c) ≤ (under Ω (endA Z E BorneA fin (.ret o) z b)).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have one : ∀ v : Bool, (c → v = true ∨ Coll b.1.ro) → ind (decide c) ≤ ind v + ind (decide (Coll b.1.ro)) := fun v k => by
    have := ind_nonneg v; have := ind_nonneg (decide (Coll b.1.ro)); have := ind_le_one (decide c)
    by_cases y : c
    · rcases k y with rfl | k
      · simp only [ind, if_true] at *; grind
      · rw [decide_eq_true k] at *; simp only [ind, if_true] at *; grind
    · rw [decide_eq_false y]; exact Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  rw [endA, playA_ret, Prog.bind]
  dsimp only
  split
  · rw [e, AX.up, via, under_ret]
    exact one _ fun y => (Classical.em _).symm.imp_left fun n => decide_eq_true (h y n).2
  · next hb =>
    rw [via, under_ret]
    exact one _ fun y => .inr (Classical.byContradiction fun n => hb (h y n).1)
attribute [local irreducible] Fips.matA Fips.expandA Gives in
theorem lost_le {w x h0 z b gs fs u v l} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (h : RelA code Rep E pad Ω w x h0 z b gs fs u v)
    (i : Noted code Ω x.W0 w l x.s z.s) :
    (under Ω (onto (askE E pad) (lost x.W (codeMachine code) (State.left (x.W, w, l), l)))).E ind ≤
      (under Ω (endA Z E BorneA AS.rbrokenA (.ret ()) z b)).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have e : (State.left (x.W, w, l)).files = (fs.filter (Honest x.W ·.1)).map fun y => (entry x.W0 E y).1 := by
    show w.files.filter _ = _
    rw [h.rel.files.1, List.filter_map]; rfl
  have g : Gives (oracleOf Ω E pad) ((State.left (x.W, w, l)).files.mapM fun y => Fips.matA ((keyIn y).take 32))
      ((fs.filter (Honest x.W ·.1)).map fun y => E.xa y.2.key.ρ) := by
    rw [e, List.mapM_map]
    refine gives_mapM _ fun y m => ?_
    show Gives _ (Fips.matA ((keyIn (y.1, filePub x.W0 (party y.1) y.2, _)).take 32)) _
    rw [key_filePub _ (h.rel.files.2 y (List.mem_filter.1 m).1).2, List.take_append_of_le_length (by rw [(Orc.pk_facts _).1]; decide),
      (Orc.pk_facts _).2.1]
    exact gives_of_tr (f := Orc.answer id E pad) (fun y => (route y).2 (Ω (route y).1)) (Orc.tr_matA _ hE hp _)
  unfold lost
  rw [if_neg (show ¬ (State.left (x.W, w, l), l).1.flag = true by show ¬ w.flag = true; rw [h.rel.flag]; nofun), gives_under (gives_onto (gives_askE Ω E pad) (g.map _))]
  refine end_bit (fin := AS.rbrokenA) (by unfold AS.rbrokenA; rfl) fun c n => ⟨borneA (h.borne n c.1), fun y => c.2 ?_⟩
  dsimp only
  rw [e, List.zip_map']
  obtain ⟨κ, gk, eU⟩ := h.partySlots.typ
  have k := h.partySlots.cor
  have sub := h.kept.sub
  rw [eU] at k y
  rw [h.kept.like] at sub ⊢
  exact (sound_two k sub h.rel i.1 i.2.1 y.1 y.2.1 y.2.2 :)
theorem late_files {τ α : Type} (f) (A : AdvA (Cmd XQ) α) : ∀ n k (s : State Lang.Store τ), A.Budget (·.cost Cmd.isCall 1) n →
    (s.2.1.flag = false → s.2.1.files.length ≤ k) → LazyTools.Rets (fun r => r.2.2.1.flag = false → r.2.2.1.files.length ≤ k + n)
      (A.via ((over1 f).adaptive (step (codeMachine code))) s) := by
  induction A with
  | ret a => exact fun n k s _ h f => Nat.le_trans (h f) (Nat.le_add_right ..)
  | coin d g ih => exact fun n k s hb h b sb => ih b n k s (hb b sb) h
  | ask q g ih =>
    intro n k s hb h
    have go := fun a s' j => ih a (n - q.cost Cmd.isCall 1) (k + q.cost Cmd.isCall 1) s' (hb.2 a) j
    rw [show k + q.cost Cmd.isCall 1 + (n - q.cost Cmd.isCall 1) = k + n by have : q.cost Cmd.isCall 1 ≤ n := hb.1; omega] at go
    have h' := fun f => Nat.le_trans (h f) (Nat.le_add_right k (q.cost Cmd.isCall 1))
    cases q with
    | corrupt p =>
      simp only [via, Over.adaptive, Prog.bind]
      split
      · exact go _ _ (by dsimp only; rw [(shed_rest ..).1, (shed_rest ..).2.2.2]; exact h')
      · exact go _ _ h'
    | base c =>
      rw [via, Over.adaptive]
      split
      · show LazyTools.Rets _ (Prog.bind (Prog.map _ (Prog.map _ (step (codeMachine code) s.1 s.2.1 c))) _)
        rw [Orc.map_bind', Orc.map_bind']
        exact rets_bind (step_files _ s.1 s.2.1 c) fun r hr => go _ _ fun f => by
          have := hr f; have := h this.1; simp only [Adaptive.cost]; omega
      · exact go _ _ h'
theorem plus_none {x y : Rat} (h : x ≤ y) : x ≤ y + (0 : Nat) / 2 ^ 528 := by simpa [Rat.div_def, Rat.zero_mul, Rat.add_zero] using h
/-- The join for an end on the record, with m queries. -/
theorem joined_noted (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) {α β : Type} {A : AdvA (Cmd XQ) α} (h : Within some W A Z ν γ)
    {fin : α → State Lang.Store (List (Past Lang.Store)) → Orc Bool} (φ : α → β) {fin' : EndA K β} (hf : OnlyHA fin')
    (hm : ∀ o s, (s.2.1.flag = false → s.2.1.files.length ≤ Z.n) → Budget (fun _ => 1) (fin o s) (896 * Z.n))
    (he : ∀ E pad Ω o w l x h0 z b gs fs u v, envLaw.Supp E → Orc.goodPads.Supp pad → RelA code Rep E pad Ω w x h0 z b gs fs u v →
      Noted code Ω x.W0 w l x.s z.s → (under Ω (onto (askE E pad) (fin o (x.W, w, l)))).E ind ≤
        (under Ω (endA Z E BorneA fin' (.ret (φ o)) z b)).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro))) :
    JoinedA (chance (stepLA (codeMachine code)) (W, start _, []) fin A) W Z 0 (advLate code room W A fun _ _ o _ => .ret (φ o)) fin' := by
  obtain ⟨hW, -, hq, hn, h0, h1, h2, h3, h4, h5⟩ := h
  have bd := fun E pad => padA_within (room := room) hR.cost W A h0 h1 pad E
  refine .of (N := Z.q + 2 ^ 32 * Z.n + 0 + 2 ^ 15 * (2 * Z.n + 0)) (m := 0) ?_ (by unfold Size.all; omega) (Nat.zero_le _) fun E =>
    ⟨fun pad _ => budget_map (bd E pad).1 _, fun pad _ => budget_map (bd E pad).2.1 _, fun pad _ => budget_map (bd E pad).2.2.1 _,
      fun pad _ => budget_map (bd E pad).2.2.2 _⟩
  rw [stepLA_eq]
  have s2 := budget_rets (late_budget (over1 fun w t c r => note w c r ++ t) code _ A hR.cost_le h0 h1 (W, start _, []))
    (late_files _ A Z.n 0 _ h1 fun _ => Nat.le_refl _) fun r hr => hm r.1 r.2 (Nat.zero_add Z.n ▸ hr)
  refine Rat.le_trans (to_ptA _ code W [] A (fun d => (hW d).1) _ s2) (plus_none (Rat.add_le_add_right.2 (times_le (by omega) ?_)))
  exact to_typed hR hB hN (fun d => (hW d).1) (fun _ _ _ hE hp => beside_noted hR hE hp) A (e := 0) (Nat.le_refl _) h0 h1 h2 h3 h4 h5 _ _ BorneA hf
    (fun _ _ _ _ => ⟨trivial, trivial⟩) fun E pad Ω o w t x h0 z b gs fs u v hE hp r _ _ _ i => he E pad Ω o w t x h0 z b gs fs u v hE hp r i
theorem noGood_num (hS : AS.StmtNoGood K) (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (_hq : Z.q ≤ 2 ^ 252) (hn : Z.n ≤ 2 ^ 59)
    {B : RAdvA K Unit} (b : Z.Holds 0 B) : typed W Z B AS.rbrokenA (boxLE K) ≤ Z.g * tieLoss (Z.all 0) + checks Z ν := by
  have a := hS codec (setupOf W) Z.cap Z.n Z.k Z.r ν (by omega) (setsOf hW) B _ _ _ _ b
  have c : _ ≤ _ + _ * tieLoss (Z.all 0) := tie_mono (r := 0) (Q := Z.g) (t := Z.q + 2 ^ 32 * (Z.n + 0) + 86 * (2 * (Z.n + 0))) (by unfold Size.all; omega) Rat.le_refl
  rw [checks_eq] at a
  refine Rat.le_trans a ?_
  rw [Rat.add_comm]
  exact Rat.add_le_add_right.2 (Rat.add_le_add_left.1 c)
theorem sureA_of (H : AG.HopsU K) (hS : AS.StmtNoGood K) (hR : Refines code room Rep) (hB : Blind Rep) : SureA code (Adaptive.reduceS code room) :=
  fun _ _ _ _ _ h =>
  have J := joined_noted hR hB H.count h (fun _ => ()) (fin' := AS.rbrokenA) (fun _ _ _ _ => trivial)
    (fin := fun _ s => lost s.1 (codeMachine code) (s.left, s.2.2)) (fun _ s hr => by
      unfold lost
      split
      · trivial
      · next f =>
        have := hr (Bool.eq_false_iff.2 f)
        have := List.length_filter_le (fun y : Id × Bytes × Bytes => decide (Honest s.1 y.1)) s.2.1.files
        exact Orc.budget_map ((Orc.budget_mapM (k := 896) (fun _ => Orc.budget_map (Orc.expandA_budget _) _) _).mono (by
          simp only [State.left]
          first | exact Nat.mul_le_mul_left _ (by omega) | (rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)))) _)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE hp r i => lost_le hE hp r i
  below_of (fin := AS.rbrokenA) (AG.storeA H) h.2.1 h.2.2.2.1 (fun _ _ _ _ => trivial) J (noGood_num hS h.1 h.2.2.1 h.2.2.2.1 J.2)
end Threshold.Moulin
