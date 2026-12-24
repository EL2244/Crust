import Sylvanite.Proof.Math.Final.ClientLim
/-! Simulated clients that ignore deviations, against those that apply them. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type} (S : Scheme Q R Leak)
  (X : S.ClientSim)

private theorem lift_bind {β γ δ : Type} {H : ∀ q, R q} {Φ : γ → δ → Prop} (c : Comp Q R β) {f g}
    (h : ∀ a, Lift Φ 0 ((f a).eval H) ((g a).eval H)) :
    Lift Φ 0 ((c >>= f).eval H) ((c >>= g).eval H) := by
  rw [eval_bind, eval_bind]; exact Lift.bind_same _ fun a _ => h a

private theorem lift_pure {γ δ : Type} {H : ∀ q, R q} {Φ : γ → δ → Prop} {a b} (h : Φ a b) :
    Lift Φ 0 ((Comp.pure a : Comp Q R γ).eval H) ((Comp.pure b : Comp Q R δ).eval H) := Lift.pure h

abbrev MarkedClients := Final.Clients S.CK ((S.CK × Bytes × List Bytes) × X.St × Bool)
abbrev PlainClients := Final.Clients S.CK ((S.CK × Bytes × List Bytes) × X.St)

/-- Drops the marks. -/
def unmark (s : S.MarkedClients X) : S.PlainClients X :=
  { s with sessions := s.sessions.map (Option.map (Prod.map id fun o => (o.1, o.2.1))) }

def Deviated (s : S.MarkedClients X) : Prop := ∃ a, some a ∈ s.sessions ∧ a.2.2.2 = true

theorem deviated_keeps (H lim q) (s : S.MarkedClients X) (h : S.Deviated X s) (o)
    (m : May H ((S.simulated X.marked true).clients lim q s) o) : S.Deviated X o.2 := by
  refine Leaves.may (P := fun o : _ × S.MarkedClients X => S.Deviated X o.2) ?_ m
  obtain ⟨a, ha, hm⟩ := h
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [clients]
  · exact .bind_all _ fun _ => ⟨a, ha, hm⟩
  · split_ifs
    · exact .bind_all _ fun _ => ⟨a, ha, hm⟩
    · exact ⟨a, ha, hm⟩
  · split
    · exact .bind_all _ fun _ => ⟨a, List.mem_append_left _ ha, hm⟩
    · exact ⟨a, List.mem_append_left _ ha, hm⟩
  · split
    · rename_i b st hj
      split_ifs
      · exact ⟨a, ha, hm⟩
      have key : ∀ st' : _ × X.St × Bool, (st.2.2 = true → st'.2.2 = true) →
          ∃ c, some c ∈ s.sessions.set j (some (b, st')) ∧ c.2.2.2 = true := fun st' e => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
        by_cases c : j = i
        · subst c
          obtain rfl : a = (b, st) := Option.some.inj (Option.some.inj (hi.symm.trans hj))
          exact ⟨(b, st'), List.mem_set (List.getElem?_eq_some_iff.1 hi).1 _, e hm⟩
        · exact ⟨a, List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_set_ne c, hi]⟩, hm⟩
      simp only [simulated, ClientSim.marked, bind_assoc, bind_map_left]
      refine .bind_all _ fun o => ?_
      rcases o with ⟨⟨l, _ | d⟩, st'⟩
      · exact key _ fun e => by simp [e]
      · simp only [bind_assoc]
        exact .bind_all _ fun _ => key _ fun e => by simp [e]
    · exact ⟨a, ha, hm⟩

theorem mapM_zip_one (f : Bytes → X.Dev → Comp Q R Bytes) (xs : List Bytes) (d : List X.Dev)
    (h : ∀ a ∈ d, a = X.one) :
    (xs.zip d).mapM (fun xd => f xd.1 X.one) = (xs.zip d).mapM fun xd => f xd.1 xd.2 := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    cases d with
    | nil => rfl
    | cons a d =>
      simp only [List.zip_cons_cons, List.mapM_cons, h a (List.mem_cons_self ..),
        ih d fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Two clients whose sessions correspond under `f` until one is `bad`. -/
theorem client_step {St St' : Type} (bl fin bl' fin') (f : St → St') (bad : St → Prop) (H lim)
    (hb : ∀ k t x, bl' k t x = Prod.map id (Option.map (Prod.map id f)) <$> bl k t x)
    (hf : ∀ st r, Lift (fun o o' => bad o.2 ∨ (o.1 = o'.1 ∧ o'.2 = f o.2)) 0
      ((fin st r).eval H) ((fin' (f st) r).eval H)) (q) (s : Final.Clients S.CK St) :
    Lift (fun (o : _ × Final.Clients S.CK St) (o' : _ × Final.Clients S.CK St') =>
        (∃ a, some a ∈ o.2.sessions ∧ bad a.2) ∨ (o.1 = o'.1 ∧
          o'.2 = { o.2 with sessions := o.2.sessions.map (Option.map (Prod.map id f)) })) 0
      (((S.client bl fin).clients lim q s).eval H) (((S.client bl' fin').clients lim q
        { s with sessions := s.sessions.map (Option.map (Prod.map id f)) }).eval H) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [clients]
  · refine lift_bind _ fun _ => lift_pure ?_
    exact .inr ⟨rfl, rfl⟩
  · split_ifs
    · refine lift_bind _ fun _ => lift_pure ?_
      exact .inr ⟨rfl, rfl⟩
    · refine lift_pure ?_
      exact .inr ⟨rfl, rfl⟩
  · rcases s.keys[k]? with _ | _ | ck
    · refine lift_pure ?_
      exact .inr ⟨rfl, by simp⟩
    · refine lift_pure ?_
      exact .inr ⟨rfl, by simp⟩
    simp only [hb, bind_map_left]
    refine lift_bind _ fun o => lift_pure ?_
    rcases o with ⟨l, _ | o⟩ <;> exact .inr ⟨rfl, by simp [Prod.map]⟩
  · simp only [List.getElem?_map]
    rcases hj : s.sessions[j]? with _ | _ | ⟨a, st⟩
    · refine lift_pure ?_
      exact .inr ⟨rfl, rfl⟩
    · refine lift_pure ?_
      exact .inr ⟨rfl, rfl⟩
    simp only [Option.map_some, Prod.map, id]
    split_ifs
    · refine lift_pure ?_
      exact .inr ⟨rfl, rfl⟩
    rw [eval_bind, eval_bind]
    refine ((hf st r).bind (δ := 0) ?_).mono (fun _ _ => id) (by simp)
    rintro ⟨o, u⟩ - ⟨o', u'⟩ - (c | ⟨rfl, rfl⟩) <;> refine lift_pure ?_
    · exact .inl ⟨_, List.mem_set (List.getElem?_eq_some_iff.1 hj).1 _, c⟩
    · exact .inr ⟨rfl, by simp [List.map_set]⟩

theorem unmark_step (H lim e q) (s : S.MarkedClients X) :
    Lift (fun (o : _ × S.MarkedClients X) (o' : _ × S.PlainClients X) =>
        (e = false ∧ S.Deviated X o.2) ∨ (o.1 = o'.1 ∧ o'.2 = S.unmark X o.2)) 0
      (((S.simulated X.marked true).clients lim q s).eval H)
      (((S.simulated X e).clients lim q (S.unmark X s)).eval H) := by
  refine (S.client_step (S.simulated X.marked true).blind (S.simulated X.marked true).finalize
    (S.simulated X e).blind (S.simulated X e).finalize (fun o => (o.1, o.2.1))
    (fun o => e = false ∧ o.2.2 = true) H lim ?_ ?_ q s).mono ?_ le_rfl
  · intro k t x
    simp only [simulated, ClientSim.marked, Functor.map_map]
    congr 1; funext o; rcases o with ⟨l, _ | o⟩ <;> rfl
  · rintro ⟨b, st, fl⟩ r
    simp only [simulated, ClientSim.marked, bind_map_left]
    refine lift_bind _ fun o => ?_
    rcases o with ⟨⟨l, _ | d⟩, st'⟩
    · refine lift_pure ?_
      exact .inr ⟨rfl, rfl⟩
    dsimp only
    by_cases c : e = true ∨ ∀ a ∈ d, a = X.one
    · have : ((b.2.2.zip d).mapM fun xd => (·.getD []) <$>
          X.fn b.1 (if e = true then X.one else xd.2) b.2.1 xd.1) =
          (b.2.2.zip d).mapM fun xd => (·.getD []) <$> X.fn b.1 X.one b.2.1 xd.1 := by
        cases e
        · exact (S.mapM_zip_one X (fun x v => (·.getD []) <$> X.fn b.1 v b.2.1 x) _ _
            (c.resolve_left (by simp))).symm
        · rfl
      rw [this]
      refine lift_bind _ fun _ => lift_pure ?_
      exact .inr ⟨rfl, rfl⟩
    · push Not at c
      refine Lift.of_forall fun o ho _ _ => Or.inl ⟨by simpa using c.1, ?_⟩
      refine Leaves.may (P := fun o : _ × _ × X.St × Bool => o.2.2.2 = true)
        (.bind_all _ fun y => ?_) ho
      show (_ || _) = true
      simpa using Or.inr c.2
  · rintro o o' (⟨a, ha, c, d⟩ | c)
    exacts [.inl ⟨c, a, ha, d⟩, .inr c]

variable {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok)
include hM

theorem marked_eq (lim) (A : Env M Leak α) :
    (S.simulated X.marked true).withClients lim A = (S.simulated X true).withClients lim A :=
  map_eq hM (fun _ s s' => s' = S.unmark X s)
    (fun H _ q s _ e => e ▸ (S.unmark_step X H lim true q s).mono (by simp) le_rfl) A
    (fun _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- `close_bad` for an event that the state shows. -/
theorem close_flag {G σ σ' : Type} {RG : G → Type} {h : ∀ q, σ → Comp Q R (RG q × σ)}
    {h' : ∀ q, σ' → Comp Q R (RG q × σ')} (Φ : σ → σ' → Prop) (bad : σ → Prop)
    (hb : ∀ H, ok H → ∀ q s, bad s → ∀ o, May H (h q s) o → bad o.2)
    (step : ∀ H, ok H → ∀ q s s', Φ s s' → Lift
      (fun o o' => bad o.2 ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0 ((h q s).eval H) ((h' q s').eval H))
    (A : M.Adv G RG α) {s s'} (hs : Φ s s') :
    Close (Pr (M.run (serve h A s)) fun o => bad o.2)
      (M.run (Prod.fst <$> serve h A s)) (M.run (Prod.fst <$> serve h' A s')) := by
  classical
  have := close_bad hM (fun _ => Φ) (fun _ => bad) hb (fun H o q s s' p _ => step H o q s s' p) A
    (fun _ _ => hs) (J := fun o => .pure (decide ¬ bad o.2))
    fun H _ o b v m => ((PMF.mem_support_pure_iff ..).1 m).trans (decide_eq_false (not_not.2 b))
  have e1 : (serve h A s >>= fun o => (hon (.pure (decide ¬ bad o.2)) : M.Prog Bool)) =
    (fun o => decide ¬ bad o.2) <$> serve h A s := rfl
  have e : ∀ p : PMF Bool, p false = Pr p (· = false) := fun p => by
    rw [Privacy.Pr_eq_tsum, tsum_eq_single false] <;> simp
  rw [e1, run_map' (fun o : α × σ => decide ¬ bad o.2), e, Privacy.Pr_map] at this
  simpa only [decide_eq_false_iff_not, not_not] using this

/-- The two simulated worlds differ only if a response with a deviation is accepted. -/
theorem dev_close (lim) (A : Env M Leak α) : Close (S.devAdv X true lim A)
    ((S.simulated X false).withClients lim A) ((S.simulated X true).withClients lim A) := by
  rw [← S.marked_eq X hM]
  exact (close_flag hM (h := (S.simulated X.marked true).clients lim)
    (h' := (S.simulated X false).clients lim) (fun s s' => s' = S.unmark X s) (S.Deviated X)
    (fun H _ => S.deviated_keeps X H lim)
    (fun H _ q s _ e => e ▸ (S.unmark_step X H lim false q s).mono
      (fun _ _ h => h.imp_left And.right) le_rfl) A (s := {}) (s' := {}) rfl).symm

end Sylvanite.Final.Scheme
