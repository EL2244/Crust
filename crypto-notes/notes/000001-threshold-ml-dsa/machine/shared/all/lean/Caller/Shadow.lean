import Caller.Play
import Lang.MachineFacts
/-! What the adversary of the game knows of the world: all but the bytes of secrets. The length of the secret part of a reply shows in the leakage. -/
namespace Threshold.Caller
open Skel hiding upd
open Lang Moulin Classical
open E2E (Y upd bytesOf)

/-- P holds of all results. -/
def Always {Q A α : Type} (P : α → Prop) : Prog Q A α → Prop
  | .ret x => P x
  | .ask _ k => ∀ a, Always P (k a)
  | .coin _ k => ∀ b, Always P (k b)
theorem Always.bind {Q A α β : Type} {P : α → Prop} {R : β → Prop} {T : Prog Q A α} {f : α → Prog Q A β} (h : Always P T)
    (hf : ∀ a, P a → Always R (f a)) : Always R (T.bind f) := by
  induction T with
  | ret x => exact hf x h
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact fun a => ih a (h a)
theorem Always.map {Q A α β : Type} {P : α → Prop} {R : β → Prop} {T : Prog Q A α} {f : α → β} (h : Always P T) (hf : ∀ a, P a → R (f a)) :
    Always R (T.map f) := h.bind hf
theorem Always.mono {Q A α : Type} {P R : α → Prop} {T : Prog Q A α} (h : Always P T) (hf : ∀ a, P a → R a) : Always R T := by
  induction T with
  | ret x => exact hf x h
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact fun a => ih a (h a)
theorem Always.both {Q A α : Type} {P R : α → Prop} {T : Prog Q A α} (h : Always P T) (k : Always R T) : Always (fun a => P a ∧ R a) T := by
  induction T with
  | ret x => exact ⟨h, k⟩
  | ask q _ ih => exact fun a => ih a (h a) (k a)
  | coin d _ ih => exact fun a => ih a (h a) (k a)
theorem Always.true {Q A α : Type} (T : Prog Q A α) : Always (fun _ => True) T := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ih
  | coin d k ih => exact ih
theorem Always.le {Q A α σ : Type} {P : α → Prop} {T : Prog Q A α} (h : Always P T) (st : Step σ Q A) (s : σ) {f g : α × σ → Rat}
    (hfg : ∀ a t, P a → f (a, t) ≤ g (a, t)) : (T.run st s).E f ≤ (T.run st s).E g := by
  induction T generalizing s with
  | ret x => simp only [Prog.run, Dist.E_pure]; exact hfg x s h
  | ask q k ih => simp only [Prog.run, Dist.E_bind]; exact Dist.E_mono _ fun r => ih r.1 (h r.1) r.2
  | coin d k ih => simp only [Prog.run, Dist.E_bind]; exact Dist.E_mono _ fun b => ih b (h b) s

def zero (b : Bytes) : Bytes := List.replicate b.length 0
/-- The replies as the adversary sees them, where n is the last word that leaked: zeros stand for the secret part. -/
def told {σ : Type} : Nat → List (Ev σ) → List (Bytes × Bytes)
  | _, [] => []
  | _, .leak [k] :: l => told k l
  | n, .reply a _ :: l => (a, List.replicate n 0) :: told n l
  | n, _ :: l => told n l
def last {σ : Type} : Nat → List (Ev σ) → Nat
  | n, [] => n
  | _, .leak [k] :: l => last k l
  | n, _ :: l => last n l
theorem told_append {σ : Type} (n : Nat) (a b : List (Ev σ)) : told n (a ++ b) = told n a ++ told (last n a) b ∧ last n (a ++ b) = last (last n a) b := by
  fun_induction told n a <;> simp_all [told, last]
def Tells (l : Events) : Prop := told 0 l = (replies l).map fun o => (o.1, zero o.2)
theorem Tells.snoc {l : Events} (h : Tells l) {e : Ev Store} (he : ∀ a b, e = .reply a b → last 0 l = b.length) : Tells (l ++ [e]) := by
  unfold Tells at *
  rw [(told_append 0 l [e]).1, h, replies, replies, List.filterMap_append, List.map_append]
  congr 1
  cases e with
  | reply a b => simp [told, zero, he a b rfl]
  | leak w => match w with
    | [] | [_] | _ :: _ :: _ => rfl
  | _ => rfl

abbrev Run (α : Type) := OptionT (StateT Events Orc) α
/-- From events that tell and meet A, x ends in events that tell, and P holds of result and events. -/
def Keeps {α : Type} (A : Events → Prop) (x : Run α) (P : α → Events → Prop := fun _ _ => True) : Prop :=
  ∀ tr, Tells tr → A tr → Always (fun r => Tells r.2 ∧ ∀ a ∈ r.1, P a r.2) (x.run.run tr)
abbrev Any : Events → Prop := fun _ => True
namespace Keeps
variable {α β : Type} {A : Events → Prop}
theorem pure (a : α) {P : α → Events → Prop} (h : ∀ tr, A tr → P a tr) : Keeps A (pure a) P := fun tr t k => ⟨t, fun _ e => by cases e; exact h tr k⟩
theorem fail {P : α → Events → Prop} : Keeps A (failure : Run α) P := fun _ t _ => ⟨t, fun _ e => by cases e⟩
theorem bind {x : Run α} {f : α → Run β} {P : α → Events → Prop} {R : β → Events → Prop} (h : Keeps A x P) (hf : ∀ a, Keeps (P a) (f a) R) :
    Keeps A (x >>= f) R := fun tr t k => Always.bind (h tr t k) fun
  | (none, _), r => ⟨r.1, fun _ e => by cases e⟩
  | (some a, u), r => hf a u r.1 (r.2 a rfl)
theorem emit (e : Ev Store) (he : ∀ tr, A tr → ∀ a b, e = .reply a b → last 0 tr = b.length) :
    Keeps A (OptionT.lift (emitP e)) fun _ tr => ∀ k, e = .leak [k] → last 0 tr = k := fun tr t k =>
  ⟨t.snoc (he tr k), fun _ _ n h => by subst h; exact (told_append 0 tr _).2⟩
theorem weak {x : Run α} {P : α → Events → Prop} (h : Keeps Any x P) : Keeps A x := fun tr t _ =>
  (h tr t trivial).mono fun _ r => ⟨r.1, fun _ _ => trivial⟩
theorem done (a : α) : Keeps A (Pure.pure a) := pure a fun _ _ => trivial
theorem next {x : Run α} {f : α → Run β} (h : Keeps Any x) (hf : ∀ a, Keeps Any (f a)) : Keeps Any (x >>= f) := h.bind hf
theorem quiet {e : Ev Store} (he : ∀ a b, e ≠ .reply a b) : Keeps Any (OptionT.lift (emitP e)) := weak (emit e fun _ _ a b h => absurd h (he a b))
theorem check (b : Bool) : Keeps A (check emitP b) fun _ tr => A tr := by
  cases b
  · exact (emit (A := A) .fault fun _ _ _ _ h => by cases h).bind fun _ => fail
  · exact pure _ fun _ h => h
theorem value (s : St) (e : Expr) : Keeps Any (value emitP s e) := by
  refine (quiet (by intro _ _ h; cases h)).next fun _ => ?_
  cases e.eval s
  · exact (quiet (by intro _ _ h; cases h)).next fun _ => fail
  · exact done _
theorem shown (s : St) (e : Expr) : Keeps Any (shown emitP s e) fun v tr => last 0 tr = v :=
  (value s e).bind fun v => (emit (.leak [v]) nofun).bind fun _ => pure _ fun _ h => h v rfl
theorem region (s : St) (x : Slice) : Keeps Any (region emitP s x) fun r tr => last 0 tr = (s.read r).toList.length :=
  (shown s x.off).weak.bind fun o => (shown s x.len).bind fun n => by
    by_cases h : o + n ≤ (s.arr x.a).size
    · rw [decide_eq_true h]
      exact (check true).bind fun _ => pure _ fun tr k => by
        rw [k]; simp only [St.read, slice, Array.length_toList, Array.size_extract]; omega
    · rw [decide_eq_false h]
      exact ((emit .fault nofun).bind (R := fun _ _ => False) fun _ => fail).bind fun _ _ _ k => k.elim
theorem loopM {γ : Type} {f : γ → Run α} (h : ∀ a, Keeps Any (f a)) (l : List γ) (acc : List α) : Keeps Any (List.mapM.loop f l acc) := by
  induction l generalizing acc with
  | nil => exact done _
  | cons a l ih => exact (h a).next fun b => ih (b :: acc)
theorem loop {f : Nat → St → Run St} (h : ∀ k s, Keeps Any (f k s)) (c k : Nat) (s : St) : Keeps Any (loop f c k s) := by
  induction c generalizing k s with
  | zero => exact done _
  | succ c ih => exact (h k s).next fun t => ih _ t
theorem xof (d : Dom) (x : Bytes) (n : Nat) : Keeps Any (OptionT.lift (xof askP d x n)) := fun tr t _ => by
  let M : MRel (StateT Events Orc) Id :=
    { R := fun {α} x _ => ∀ tr : Events, Always (fun r : α × Events => r.2 = tr) (x.run tr), pure := fun _ _ => rfl
      bind := fun hx hf tr => Always.bind (hx tr) fun r e => e ▸ hf r.1 r.2 }
  exact Always.bind (M.xof (ask := askP) (ask' := fun _ _ => 0) (fun _ _ _ => rfl) d x n tr) fun r e => ⟨e ▸ t, fun _ _ => trivial⟩
theorem exec (c : Stmt) (s : St) : Keeps Any (exec askP emitP c s) := by
  have r := fun s x => (region s x).weak (A := Any)
  have w := fun s x => (shown s x).weak (A := Any)
  have k := fun b => (check (A := Any) b).weak (A := Any)
  induction c generalizing s with
  | skip => exact done _
  | seq a b iha ihb => exact (iha s).next ihb
  | set x e => exact (value _ _).next fun _ => done _
  | put a i e => exact (w _ _).next fun _ => (value _ _).next fun _ => (k _).next fun _ => done _
  | ite c a b iha ihb =>
    refine (w _ _).next fun v => ?_
    by_cases h : v = 0
    · simp only [h, if_true]; exact ihb s
    · simp only [h, if_false]; exact iha s
  | «for» i lo hi body ih => exact (w _ _).next fun _ => (w _ _).next fun _ => loop (fun _ _ => ih _) _ _ _
  | call h body res x args arrs ih =>
    exact (loopM (value s) _ _).next fun _ => (loopM (r s) _ _).next fun _ => (k _).next fun _ => (ih _).next fun _ => (value _ _).next fun _ => done _
  | xof d dst parts => exact (loopM (r s) _ _).next fun _ => (r _ _).next fun _ => (quiet (by intro _ _ h; cases h)).next fun _ => (xof _ _ _).next fun _ => done _
  | reveal x e => exact (value _ _).next fun _ => (quiet (by intro _ _ h; cases h)).next fun _ => done _
  | reveals dst src => exact (r _ _).next fun _ => (r _ _).next fun _ => (k _).next fun _ => (quiet (by intro _ _ h; cases h)).next fun _ => done _
  | commit a b c => exact (r _ _).next fun _ => (r _ _).next fun _ => (k _).next fun _ => (quiet (by intro _ _ h; cases h)).next fun _ => done _
  | reply a b =>
    exact (r _ _).next fun _ => (region _ _).bind fun _ => (emit _ fun _ h _ _ e => by cases e; exact h).bind fun _ => done _
  | stop => exact fail
end Keeps
/-- The events of each call of a program tell the lengths of the secret parts of its replies. -/
theorem events_tell (p : Proc) (ins : List Bytes) : Always Tells (p.events ins) :=
  Always.map (P := fun r : Unit × Events => Tells r.2) (Always.bind ((((Keeps.check (A := Any) _).weak (A := Any)).next fun _ => Keeps.exec _ _) [] rfl trivial)
    fun (_, _) h => h.1) fun _ h => h

variable {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ)
/-- The world without the bytes of secrets, and of each process only party and kind. -/
def dim (P : Id × Entry) : Moulin.Proc Unit := ⟨P.1, ⟨P.2, 0, [], [], []⟩, [], [], ()⟩
def shadow : World Unit :=
  ⟨w.ek, fun p => zero (w.secret p), w.files.map fun y => (y.1, y.2.1, zero y.2.2), w.procs.map fun P => dim (P.who, P.task.e), [], false⟩
def wrote (p : Id) (l : List (Ev Bytes)) : List (Id × Bytes × Bytes) := ((told 0 l).filter (·.2 ≠ [])).map fun o => (p, o.1.take FP, o.2)
/-- The shadow after a command that the game carries out, from the answer. -/
noncomputable def after (t : World Unit) : Cmd Q → Ans → World Unit
  | .make p, .seen l => if Honest W p ∧ t.ek p = none then
      let o := (told 0 l).headD ([], []); { t with ek := upd t.ek p (some o.1), secret := upd t.secret p o.2 } else t
  | .claim p ek, _ => if ¬ Honest W p ∧ t.ek p = none ∧ ek.length = EK then { t with ek := upd t.ek p (some ek.nat) } else t
  | .start p e .., .seen l => { t with procs := t.procs ++ [dim (p, e)], files := wrote p l ++ t.files }
  | .call h .., .seen l => t.procs[h]?.elim t fun P => { t with files := wrote P.who l ++ t.files }
  | .copy h kg, _ => { t with procs := t.procs ++ t.procs[h]?.toList.filter fun P => decide (P.task.e = .keygen) == kg }
  | _, _ => t

theorem told_see (n : Nat) (l : List (Ev σ)) : told n (l.map (see m)) = told n l := by
  induction l generalizing n with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | leak w => match w with
      | [] | [_] | _ :: _ :: _ => exact ih _
    | reply a b => exact congrArg _ (ih _)
    | _ => exact ih _
theorem zero_nil {b : Bytes} : zero b = [] ↔ b = [] := by simp [zero]
theorem wrote_see {m : Machine Q Store} {l : Events} (h : Tells l) (p : Id) : wrote p (l.map (see m)) =
    (((replies l).filter (·.2 ≠ [])).map fun o => (p, o.1.take FP, o.2)).map fun y => (y.1, y.2.1, zero y.2.2) := by
  rw [wrote, told_see, h, List.filter_map, List.map_map, List.map_map]
  congr 1; exact List.filter_congr fun o _ => by simp [zero_nil]
theorem input_shadow (p : Id) (e : Entry) (o : Num) (inp : Bytes) :
    (shadow w).input W p e o inp = (w.input W p e o inp).map fun y => (y.1, zero y.2) := by
  have f : (((shadow w).files.filter fun x => x.2.1.take 64 = inp.take 64).find? (·.1 = p)).map (·.2) =
      (((w.files.filter fun x => x.2.1.take 64 = inp.take 64).find? (·.1 = p)).map (·.2)).map fun y => (y.1, zero y.2) := by
    simp only [shadow, List.filter_map, List.find?_map, Option.map_map]; rfl
  have d : ∀ d, (shadow w).comDescr W d = w.comDescr W d := fun _ => rfl
  have n : ((shadow w).files.filter fun x => x.2.1.take 64 = inp.take 64) = [] ↔ (w.files.filter fun x => x.2.1.take 64 = inp.take 64) = [] := by
    simp only [shadow, List.filter_map, List.map_eq_nil_iff]; rfl
  cases e <;> simp only [World.input, f, d, n, Option.map_none]
  · cases w.comDescr W p.1 <;> rfl
  · cases (w.files.filter fun x => x.2.1.take 64 = inp.take 64).find? (·.1 = p) <;> cases w.comDescr W o <;> rfl
  · split
    · rfl
    · cases w.comDescr W p.1 <;> cases w.comDescr W o <;> rfl

/-- The answer and the world after a command lead to the shadow that after computes. -/
def Follows (c : Cmd XQ) (r : Ans × World σ) : Prop := shadow r.2 = after W (shadow w) c r.1
variable (code : Entry → Lang.Proc) (w : World Store)
theorem exec_tells (e : Entry) (s : Store) (x : In) : Always Tells ((codeMachine code).exec e s x) := events_tell _ _
theorem follows_xof (p : XQ) : Always (Follows W w (.xof p)) (step (codeMachine code) W w (.xof p)) := fun _ => rfl
theorem follows_make (p : Id) : Always (Follows W w (.make p)) (step (codeMachine code) W w (.make p)) := by
  simp only [step]; split
  · next h =>
    intro ys
    refine (exec_tells code _ _ _).map fun l t => ?_
    simp only [Follows, after, show (shadow w).ek p = w.ek p from rfl, if_pos h, told_see]
    rw [t]
    cases replies l <;> simp only [shadow, List.map_nil, List.map_cons, List.headD_nil, List.headD_cons, World.mk.injEq, true_and, and_true] <;>
      funext q <;> simp only [upd] <;> split <;> rfl
  · next h => simp only [Always, Follows, after, show (shadow w).ek p = w.ek p from rfl, if_neg h]
theorem follows_claim (p : Id) (ek : Octets) : Always (Follows W w (.claim p ek)) (step (codeMachine code) W w (.claim p ek)) := by
  simp only [step, Always, Follows, after, show (shadow w).ek p = w.ek p from rfl]
  split <;> rfl
theorem follows_copy (h : Nat) (kg : Bool) : Always (Follows W w (.copy h kg)) (step (codeMachine code) W w (.copy h kg)) := by
  simp only [step, Always, Follows, after, shadow, List.map_append, List.getElem?_map]
  cases w.procs[h]? with
  | none => rfl
  | some P => simp only [Option.toList, Option.map_some, List.filter, dim]; cases (decide (P.task.e = .keygen) == kg) <;> rfl
theorem follows_start (p : Id) (o : Num) (a b : Nat) (inp coins : Octets) (c : Call) (s : Store) (priv : Bytes) :
    Always (Follows W w (.start p c.e o a b inp coins : Cmd XQ))
      (w.run (codeMachine code) ⟨p, c, [], [], s⟩ c priv fun t _ => w.procs ++ [⟨p, c, [], [], t⟩]) :=
  (exec_tells code _ _ _).map fun l t => by simp only [Follows, after, wrote_see t, shadow, List.map_append]; rfl
theorem follows_call {h : Nat} {P : Moulin.Proc Store} (hP : w.procs[h]? = some P) (e : Entry) (inp msg : Octets) (c : Call) (put : Store → Bool → Moulin.Proc Store)
    (hp : ∀ t a, (put t a).who = P.who ∧ (put t a).task = P.task) :
    Always (Follows W w (.call h e inp msg : Cmd XQ)) (w.run (codeMachine code) P c [] fun t a => w.procs.set h (put t a)) :=
  (exec_tells code _ _ _).map fun l t => by
    simp only [Follows, after, shadow, List.map_append, List.getElem?_map, hP, Option.map_some, Option.elim_some, List.map_set, hp]
    rw [wrote_see t]
    congr 1
    obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 hP
    exact List.ext_getElem? fun i => by
      rw [List.getElem?_set]; split
      · next e => subst e; simp [k]
      · rfl
end Threshold.Caller
