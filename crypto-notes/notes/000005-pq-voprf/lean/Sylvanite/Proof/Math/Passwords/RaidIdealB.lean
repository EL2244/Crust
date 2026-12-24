import Sylvanite.Proof.Math.Passwords.RaidIdealA
import Sylvanite.Proof.Math.Passwords.HardenIdealB
/-! The game on cells keeps the used points hidden unless the input was tested. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par Nm Z isOwn Rec pt settle_corrupt)
variable [Channel]
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par}

variable (π) in
structure Hid (C : List ℕ) (a : Aux) (r : Rec) : Prop where
  names : ∀ j ∈ r.1, j.1 = ((j.2.1, j.2.2.2.1, a.x), j.2.2, a.x) ∧ (j.2.1, j.2.2.2.1) ∈ a.used
  opn : ∀ t : Triple, r.2 (pt t) → t ∈ a.tested ∨ (π.offline = false ∧ t.1 ∈ C ∧ ∀ u ∈ a.used, u.1 ≠ t.1)
  apart : a.spent = false → π.offline = false → ∀ u ∈ a.used, u.1 ∉ C

/-- What a call keeps. -/
def Keep (a₀ a : Aux) : Prop := a.x = a₀.x ∧ a.used = a₀.used

variable (π) in
abbrev J (C : List ℕ) (a₀ : Aux) (s : Uc.Fn × Aux) (r : Rec) : Prop :=
  s.1.corrupt = C ∧ Hid π C s.2 r ∧ Keep a₀ s.2

theorem Hid.spend {C a r} (h : Hid π C a r) : Hid π C { a with spent := true } r :=
  ⟨h.names, h.opn, fun e => by cases e⟩

theorem Hid.other {C a} {r : Rec} (h : Hid π C a r) {p : Point} (hp : ¬ isOwn p) :
    Hid π C a (r.1, fun p' => r.2 p' ∨ p' = p) :=
  ⟨h.names, fun t e => h.opn t (e.resolve_right fun e => hp (e ▸ trivial)), h.apart⟩

theorem readOwn_tk {C a₀ f a r} (t : Triple) (h : J π C a₀ (f, a) r) :
    Tk (markPt ef blank) (fun o r => J π C a₀ o.2 r) (readOwn ef blank π true t f a) r := by
  obtain ⟨e, h, k⟩ := h
  unfold readOwn
  dsimp only
  split_ifs with c
  · exact ⟨e, h.spend, k⟩
  · intro y
    refine ⟨e, ⟨h.names, fun u hu => ?_, fun s => ?_⟩, k⟩
    · rcases hu with hu | hu
      · exact (h.opn u hu).imp_left (.tail _)
      · have : u = t := by
          simp only [pt, Prod.mk.injEq, Index.own.injEq] at hu; exact Prod.ext hu.1 hu.2
        exact .inl (this ▸ .head _)
    · refine h.apart ?_
      simp only [Aux.recount, Aux.test, Bool.or_eq_false_iff] at s
      exact s.1.1

theorem acc_tk (ho : π.offline → IsEmpty ef.E) {C a₀} (q) (s : Uc.Fn × Aux) (r) (h : J π C a₀ s r) :
    Tk (markPt ef blank) (fun o r => J π C a₀ o.2 r) (acc ef ob blank π true q s) r := by
  obtain ⟨f, a⟩ := s
  rcases q with (e | q | p) | t
  · intro y
    refine ⟨h.1, ⟨h.2.1.names, fun t ht => ?_, h.2.1.apart⟩, h.2.2⟩
    rcases ht with ht | ht
    · exact h.2.1.opn t ht
    · have off : π.offline = false := by
        cases c : π.offline
        · rfl
        · exact (ho c).elim e.1
      simp only [not_or, pt, Uc.Fn.locked, isOwn, not_not, and_true, Bool.true_and, Bool.not_eq_true] at ht
      have c : t.1 ∈ C := h.1 ▸ ht.1.1
      exact .inr ⟨off, c, fun u hu e => h.2.1.apart ht.1.2 off u hu (e ▸ c)⟩
  · exact fun _ => h
  · unfold acc
    dsimp only
    split_ifs
    · exact h
    · rcases p with ⟨i | ⟨r', l⟩, t⟩
      · exact readOwn_tk _ h
      · exact fun _ => ⟨h.1, h.2.1.other id, h.2.2⟩
  · unfold acc
    dsimp only
    split
    · rename_i g e
      refine Tk.map (readOwn_tk (C := C) (a₀ := a₀) _ ⟨?_, h.2⟩) fun _ _ => id
      unfold Uc.Fn.spend at e
      split_ifs at e <;> cases e <;> exact h.1
    · exact h

theorem simA_tk (ho : π.offline → IsEmpty ef.E) {C a₀} (q t) (s : Uc.Fn × Aux) (r) (h : J π C a₀ s r) :
    Tk (markPt ef blank) (fun o r => J π C a₀ o.2.2 r) (simA ef ob blank X π true q t s) r :=
  Tk.map (Tk.sim (J π C a₀) (acc_tk ho) (All.triv _) h) fun _ _ e => e.2

variable (π) in
abbrev K (a₀ : Aux) (s : TS ef ob blank X) (r : Rec) : Prop := J π s.2.2.1.corrupt a₀ s.2.2 r

theorem tcall_tk (ho : π.offline → IsEmpty ef.E) {a₀ : Aux} (q) (s : TS ef ob blank X) (r) (h : K π a₀ s r) :
    Tk (markPt ef blank) (fun o r => K π a₀ o.2 r) (tcall ef ob blank hard S X ver π true q s) r := by
  obtain ⟨l₀, t, f, a⟩ := s
  have up : ∀ {C} {g : Uc.Fn} {a r}, J π C a₀ (g, a) r → ∀ g' : Uc.Fn, g'.corrupt = g.corrupt →
      J π g'.corrupt a₀ (g', a) r := fun h g' e => ⟨rfl, by rw [e, h.1]; exact h.2.1, h.2.2⟩
  rcases q with b | n | _ | _ | i | ⟨i, tag, req⟩ | ⟨pk, kref⟩ | ⟨k, tag, x⟩ | ⟨j | ⟨nm, z⟩ | y | ⟨i, x, y⟩ | ⟨i, kref⟩, resp⟩
  · exact fun _ => ⟨rfl, ⟨h.2.1.names, h.2.1.opn, h.2.1.apart⟩, h.2.2⟩
  · unfold tcall
    dsimp only
    split_ifs
    · exact fun _ => ⟨rfl, ⟨h.2.1.names, h.2.1.opn, h.2.1.apart⟩, h.2.2⟩
    · exact fun _ _ => h
  · exact h
  · exact Tk.bind (simA_tk ho _ _ _ _ h) fun ⟨_, _, _, _⟩ _ e => up e _ rfl
  · unfold tcall
    dsimp only
    split_ifs
    · exact h
    · refine Tk.map (simA_tk (C := i :: f.corrupt) (a₀ := a₀) ho _ _ _ _
        ⟨rfl, ⟨h.2.1.names, fun t e => ?_, fun s off u hu => ?_⟩, h.2.2⟩) fun ⟨_, _, _, _⟩ _ e => up e _ rfl
      · exact (h.2.1.opn t e).imp_right fun e => ⟨e.1, .tail _ e.2.1, e.2.2⟩
      · simp only [Aux.recount, off, Bool.or_eq_false_iff, Bool.not_false, Bool.true_and, List.any_eq_false,
          decide_eq_true_eq] at s
        exact s.2 u hu
  · unfold tcall
    dsimp only
    split_ifs
    · exact h
    · refine Tk.bind (simA_tk ho _ _ _ _ h) fun ⟨⟨_, ok⟩, _, g, _⟩ _ e => ?_
      dsimp only
      split_ifs
      · exact up e _ rfl
      · refine Tk.bind (simA_tk ho _ _ _ _ (up e _ ?_)) fun ⟨_, _, _, _⟩ _ e => up e _ rfl
        unfold Uc.Fn.grant; split_ifs <;> rfl
  · exact Tk.bind (simA_tk ho _ _ _ _ h) fun ⟨_, _, _, _⟩ _ e => up e _ rfl
  · unfold tcall
    dsimp only
    split
    · exact up h _ rfl
    · exact Tk.bind (simA_tk ho _ _ _ _ h) fun ⟨_, _, _, _⟩ _ e => up e _ rfl
  · unfold tcall
    dsimp only
    split
    · exact h
    · rename_i s _
      refine Tk.bind (simA_tk ho _ _ _ _ h) fun ⟨⟨_, v⟩, _, g, a⟩ r e => ?_
      have use := up e g rfl
      dsimp only
      split
      · exact ⟨rfl, use.2⟩
      · rename_i is g' e'
        have : g'.corrupt = g.corrupt := by
          split_ifs at e'
          exact (settle_corrupt e').trans rfl
        exact up use g' this
  · unfold tcall
    dsimp only
    split
    · split_ifs with c
      · exact h
      · intro b
        refine ⟨rfl, ⟨fun j hj => ?_, h.2.1.opn, h.2.1.apart⟩, h.2.2⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact ⟨rfl, by simpa using (not_or.1 c).2⟩
        · exact h.2.1.names j hj
    · exact h
  · exact ⟨rfl, ⟨h.2.1.names, h.2.1.opn, h.2.1.apart⟩, h.2.2⟩
  · exact h
  · unfold tcall
    dsimp only
    split
    · split_ifs
      · exact fun _ => h
      · exact h
    · exact h

theorem Hid.expose {f : Uc.Fn} {a r} (h : Hid π f.corrupt a r) (kref tag) :
    Hid π f.corrupt (exposeAt π true f kref tag a) r := by
  unfold exposeAt
  split
  · rename_i i _
    dsimp only
    split_ifs with c
    · exact h.spend
    · have ap : π.offline = false → ∀ u ∈ (i, tag) :: a.used, u.1 ∉ f.corrupt := fun off u hu => by
        simp only [Aux.recount, Aux.use, off, Bool.or_eq_true, Bool.not_false, Bool.true_and, List.any_eq_true,
          decide_eq_true_eq, not_or, not_exists, not_and] at c
        exact c.2 u hu
      exact ⟨fun j hj => ⟨(h.names j hj).1, .tail _ (h.names j hj).2⟩,
        fun t ht => (h.opn t ht).imp_right fun e => ⟨e.1, e.2.1, fun u hu e' => ap e.1 u hu (e' ▸ e.2.1)⟩, fun _ => ap⟩
  · exact h.spend

theorem Hid.guess {f : Uc.Fn} {a r} (h : Hid π f.corrupt a r) (x) : Hid π f.corrupt (guessAt π true f x a) r := by
  unfold guessAt
  dsimp only
  split_ifs
  · exact h.spend
  · refine ⟨h.names, h.opn, fun s => h.apart ?_⟩
    simp only [Aux.recount, Bool.or_eq_false_iff] at s
    exact s.1.1

theorem Hid.before {f : Uc.Fn} {a r} (h : Hid π f.corrupt a r) (q s) : Hid π f.corrupt (before shape π true q s f a) r := by
  have sec : ∀ {a b}, Hid π f.corrupt a r → Hid π f.corrupt { a with second := b } r := fun h => ⟨h.names, h.opn, h.apart⟩
  cases q <;> simp only [Raid.before] <;> refine sec ?_ <;> try exact h
  iterate 2
    split
    · split_ifs <;> first | exact h.expose .. | exact h.spend
    exact h
  · rename_i i
    cases s.made[i]?
    · exact h
    · simp only [Option.elim]
      split_ifs
      exacts [h.spend, h.expose ..]

theorem after_hid {s : TS ef ob blank X} {r} (h : Hid π s.2.2.1.corrupt s.2.2.2 r) (q old new) :
    let t := after ef ob blank X π true q old new s
    Hid π t.2.2.1.corrupt t.2.2.2 r ∧ t.2.2.2.used = s.2.2.2.used := by
  have g : ∀ x, (guessAt π true s.2.2.1 x s.2.2.2).used = s.2.2.2.used := fun x => by
    unfold guessAt; dsimp only; split_ifs <;> rfl
  unfold after
  split
  iterate 2
    split
    · split_ifs
      exacts [⟨h.guess _, g _⟩, ⟨h, rfl⟩]
    · exact ⟨h, rfl⟩
  exact ⟨h, rfl⟩

end Sylvanite.Pw.Raid
