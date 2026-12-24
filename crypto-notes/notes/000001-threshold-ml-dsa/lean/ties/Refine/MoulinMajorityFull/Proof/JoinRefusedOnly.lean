import Refine.MoulinMajorityFull.Proof.JoinPoints
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Refused
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} {s : Prop}

def Fine (s : Prop) : Query → Prop
  | .fn f => s → ¬ Risky (.inr f)
  | .ora z => s → ¬ Risky (.inl z)
  | .trade _ => False
  | _ => ¬ s
inductive Only (s : Prop) (P : α → Prop) : Prog Query Query.Ans α → Prop
  | ret {a : α} : P a → Only s P (.ret a)
  | draw {β : Type} {p : PMF β} {k : β → Prog Query Query.Ans α} : (∀ b, Only s P (k b)) → Only s P (.draw p k)
  | ask {q : Query} {k : q.Ans → Prog Query Query.Ans α} : Fine s q → (∀ a, Only s P (k a)) → Only s P (.ask q k)

theorem Only.bind {P : α → Prop} {Q : β → Prop} {p : Prog Query Query.Ans α} (hp : Only s P p)
    {f : α → Prog Query Query.Ans β} (hf : ∀ a, P a → Only s Q (f a)) : Only s Q (p >>= f) := by
  induction hp with
  | ret ha => exact hf _ ha
  | draw _ ih => exact .draw fun b => ih b
  | ask hq _ ih => exact .ask hq fun a => ih a
theorem Only.next (X : Tables) {P : α → Prop} {p : Prog Query Query.Ans α} (hp : Only s P p) (l : Line) :
    (∀ a l', MoulinMajorityFull.next X p l = .done a l' → P a) ∧ ∀ m k l', MoulinMajorityFull.next X p l ≠ .wait m k l' := by
  induction hp generalizing l with
  | ret ha => exact ⟨fun _ _ e => by cases e; exact ha, nofun⟩
  | draw _ ih => exact ih _ l
  | @ask q k hq _ ih =>
    cases q <;> simp only [MoulinMajorityFull.next]
    case trade => exact hq.elim
    case spent => exact ⟨nofun, nofun⟩
    case fn | ora | leave => exact ih _ _
    all_goals split <;> first | exact ih _ _ | exact ⟨nofun, nofun⟩
theorem Only.ends (X : Tables) {P : α → Prop} {p : Prog Query Query.Ans α} (hp : Only s P p) (hs : s) (l : Line) :
    (∃ a, P a ∧ Ends X p l a l) ∧ PointsIn X p l [] := by
  induction hp with
  | ret ha => exact ⟨⟨_, ha, rfl, rfl⟩, fun _ hz => absurd hz List.not_mem_nil⟩
  | draw _ ih => exact ih _
  | @ask q k hq _ ih =>
    cases q
    case fn | ora => exact ⟨(ih _).1, fun z hz hr => (List.mem_cons.1 hz).elim (fun e => absurd (e ▸ hr) (hq hs)) fun hz => (ih _).2 z hz hr⟩
    case trade => exact hq.elim
    all_goals exact absurd hs hq

def OnlyP (s : Prop) (P : α → Prop) (p : Prg α) : Prop :=
  Only s (fun r : Except Halt α => match r with | .ok a => P a | .error e => s → e = .fail) p.run
abbrev Any (s : Prop) (p : Prg α) : Prop := OnlyP s (fun _ => True) p
theorem onlyP_pure {P : α → Prop} {a : α} (h : P a) : OnlyP s P (pure a : Prg α) := .ret h
theorem onlyP_halt {P : α → Prop} {h : Halt} (e : s → h = .fail) : OnlyP s P (halt h : Prg α) := .ret e
theorem any_query {q : Query} (hq : Fine s q) : Any s (query q) := .ask hq fun _ => .ret trivial
theorem onlyP_bind {P : α → Prop} {Q : β → Prop} {x : Prg α} (hx : OnlyP s P x) {f : α → Prg β}
    (hf : ∀ a, P a → OnlyP s Q (f a)) : OnlyP s Q (x >>= f) := by
  unfold OnlyP at *
  rw [ExceptT.run_bind]
  refine hx.bind fun x hr => ?_
  rcases x with e | a
  exacts [.ret hr, hf a hr]
theorem any_bind {Q : β → Prop} {x : Prg α} (hx : Any s x) {f : α → Prg β} (hf : ∀ a, OnlyP s Q (f a)) : OnlyP s Q (x >>= f) :=
  onlyP_bind hx fun a _ => hf a
theorem any_pure (a : α) : Any s (pure a : Prg α) := onlyP_pure trivial
theorem any_map {x : Prg α} (f : α → β) (hx : Any s x) : Any s (f <$> x) := by
  rw [← bind_pure_comp]; exact any_bind hx fun _ => any_pure _
theorem any_seq {p : Prg (α → β)} {q : Prg α} (hp : Any s p) (hq : Any s q) : Any s (p <*> q) := by
  rw [seq_eq_bind_map]; exact any_bind hp fun f => any_map f hq
theorem any_need (p : Prop) [Decidable p] : Any s (need p) := by
  unfold need; split_ifs
  exacts [any_pure _, .ret fun _ => rfl]
theorem any_mapM {l : List α} {g : α → Prg β} (hg : ∀ x, Any s (g x)) : Any s (l.mapM g) := by
  induction l with
  | nil => exact any_pure _
  | cons x l ih => rw [List.mapM_cons]; exact any_bind (hg x) fun _ => any_bind ih fun _ => any_pure _
theorem any_filterM {l : List α} {f : α → Prg Bool} (hf : ∀ a, Any s (f a)) : Any s (l.filterM f) := by
  suffices h : ∀ acc : List α, Any s (List.filterAuxM f l acc) by
    unfold List.filterM; exact any_bind (h []) fun _ => any_pure _
  induction l with
  | nil => exact fun _ => any_pure _
  | cons a l ih => intro acc; simp only [List.filterAuxM]; exact any_bind (hf a) fun _ => ih _
theorem any_foldlM {l : List β} {f : γ → β → Prg γ} (hf : ∀ c x, Any s (f c x)) (c : γ) : Any s (l.foldlM f c) := by
  induction l generalizing c with
  | nil => exact any_pure _
  | cons x l ih => rw [List.foldlM_cons]; exact any_bind (hf c x) ih
theorem any_each (n : ℕ) (f : Fin n → Prg β) (hf : ∀ i, Any s (f i)) : Any s (each n f) := by
  induction n with
  | zero => exact any_pure _
  | succ n ih => unfold each; exact any_bind (hf 0) fun _ => any_bind (ih _ fun i => hf i.succ) fun _ => any_pure _
theorem any_hash (w : String) (p : List Bytes) : Any s (hashAt w p) := any_map _ (any_query fun _ => id)
theorem any_g {w : String} (hw : s → label w ∈ [label "tie", label "seed", label "key", label "source"]) (p : List Bytes) :
    Any s (gAt w p) := any_query fun h r => r (hw h)
theorem any_prf {w : String} (hw : s → label w ∈ [label "echo", label "run", label "pair"]) (k : Bytes) (p : List Bytes) :
    Any s (prfAt k w p) := any_query fun h r => r (hw h)

def OnlyR (s : Prop) (P : α → Here G → Prop) (x : Run G α) (H : Here G) : Prop := OnlyP s (fun r => P r.1 r.2) (x.run H)
variable {P : α → Here G → Prop} {Q : β → Here G → Prop} {H : Here G}
theorem onlyR_bind {x : Run G α} (hx : OnlyR s P x H) {f : α → Run G β} (hf : ∀ a H', P a H' → OnlyR s Q (f a) H') :
    OnlyR s Q (x >>= f) H := by
  unfold OnlyR at *
  rw [StateT.run_bind]
  exact onlyP_bind hx fun p hp => hf p.1 p.2 hp
theorem onlyR_pure {a : α} (h : P a H) : OnlyR s P (pure a) H := onlyP_pure h
theorem onlyR_lift {R : α → Prop} {p : Prg α} (hp : OnlyP s R p) : OnlyR s (fun a H' => R a ∧ H' = H) (lift p) H := by
  unfold OnlyR lift
  rw [StateT.run_lift]
  exact onlyP_bind hp fun a ha => onlyP_pure ⟨ha, rfl⟩
theorem lift_bind {R : α → Prop} {p : Prg α} (hp : OnlyP s R p) {f : α → Run G β} (hf : ∀ a, R a → OnlyR s Q (f a) H) :
    OnlyR s Q (lift p >>= f) H := onlyR_bind (onlyR_lift hp) fun a _ h => h.2 ▸ hf a h.1
theorem get_bind {f : Here G → Run G β} (hf : OnlyR s Q (f H) H) : OnlyR s Q (get >>= f) H := hf
theorem set_bind {H' : Here G} {f : PUnit → Run G β} (hf : OnlyR s Q (f ⟨⟩) H') : OnlyR s Q (set H' >>= f) H := hf
theorem onlyR_halt {h : Halt} (e : s → h = .fail) : OnlyR s P (lift (halt h)) H := onlyP_halt e

theorem any_entry (H : Here G) (b : Message G) (f : MoulinMajority.Field G) : Any s (H.entry b f) := by
  unfold Here.entry
  split
  all_goals first
    | exact any_pure _
    | split
      · exact any_map _ (any_mapM fun ⟨_, _⟩ => any_map _ (any_g (by simp) _))
      · exact any_map _ (any_mapM fun _ => any_map _ (any_g (by simp) _))
      · exact any_pure _
theorem any_tag (H : Here G) (o w i j x) : Any s (H.tag o w i j x) := any_map _ (any_prf (by simp) _ _)
theorem any_message (H : Here G) (b : Message G) : Any s (H.message b) := by
  unfold Here.message
  refine any_map _ (any_mapM fun f => any_bind (any_entry H b f) fun x => ?_)
  cases f <;> (try exact any_pure _) <;>
    (split_ifs <;> first | exact any_pure _ | exact any_map _ (any_mapM fun _ => any_tag ..))
theorem any_spoiled (H : Here G) (x : Cut G) : Any s (H.spoiled x) := by
  unfold Here.spoiled
  refine any_map _ (any_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  cases f <;> first | exact any_pure _ | exact any_map _ (any_tag ..)
theorem only_keyed (hs : ¬ s) (H : Here G) (K : Kem) (x : Cut G) : OnlyP s (·.l = H.l) (H.keyed K x) := by
  unfold Here.keyed
  dsimp only
  split_ifs
  all_goals refine any_bind (by first | exact any_pure _ | exact any_hash ..) fun y => ?_
  all_goals exact any_bind (any_mapM fun ⟨⟨_, j⟩, ct⟩ => any_bind (any_need _) fun _ => any_bind (any_prf (by simp) _ _) fun _ =>
    any_bind (any_query (q := .dec _) hs) fun _ => any_bind (any_prf (by simp) _ _) fun _ => any_pure _) fun got =>
    any_bind (any_mapM fun j => any_map _ (any_prf (by simp) _ _)) fun _ => onlyP_pure rfl
theorem any_arc (hs : ¬ s) (H : Here G) (o i j : Party G) : Any s (H.arc o i j) := by
  unfold Here.arc
  dsimp only
  refine any_bind (any_mapM fun u => any_seq (any_map _ ?_) ?_) fun v => any_pure _
  all_goals
    split_ifs
    · exact any_map _ (any_prf (absurd · hs) _ _)
    · split
      exacts [any_map _ (any_g (absurd · hs) _), any_pure _]
    · exact any_pure _
theorem only_head (H : Here G) (c p : Bytes) (ht : H.l.task.attempts = 0) :
    OnlyR s (fun y H' => y.n = H.l.n ∧ H'.l.n = H.l.n + 1 ∧ H'.l.task = H.l.task) (Here.takeHead c p) H := by
  unfold Here.takeHead
  apply get_bind
  dsimp only
  split
  · split
    on_goal 1 => refine lift_bind (any_entry ..) fun _ _ => lift_bind (any_need _) fun _ _ => ?_
    all_goals
      refine lift_bind (R := fun _ => True) (by split_ifs <;> first | exact any_pure _ | exact any_spoiled ..) fun bad _ => ?_
      refine lift_bind (R := fun _ => True) (by split_ifs <;> first | exact any_pure _ | exact any_hash ..) fun rid _ => ?_
      refine lift_bind (any_hash ..) fun dg _ => ?_
      refine lift_bind (R := fun _ => True) (by rw [if_neg fun a => a.2 ht]; exact any_pure _) fun a _ => ?_
      refine lift_bind (any_need _) fun _ _ => ?_
      split
      · rw [if_pos ht]; exact onlyR_halt fun _ => rfl
      · exact set_bind (onlyR_pure ⟨rfl, rfl, rfl⟩)
  · exact onlyR_halt fun _ => rfl
theorem only_tail (K : Kem) (H : Here G) (y : Landing G) (hs : s → 2 ≤ y.n ∧ y.n ≠ 22) :
    OnlyR s (fun _ H' => H'.l.n = H.l.n ∧ H'.l.task = H.l.task) (Here.takeTail K y) H := by
  unfold Here.takeTail
  apply get_bind
  dsimp only
  refine lift_bind (R := (·.l = H.l)) ?_ fun H' e => lift_bind (R := fun _ => True) ?_ fun _ _ =>
    lift_bind (R := fun _ => True) ?_ fun _ _ => lift_bind (R := fun _ => True) ?_ fun _ _ =>
    set_bind (onlyR_pure ⟨congrArg (·.n) e, congrArg (·.task) e⟩)
  all_goals split_ifs with c
  any_goals exact onlyP_pure (by trivial)
  · exact only_keyed (fun a => by have := hs a; omega) ..
  · have n : ¬ s := fun a => by have := hs a; omega
    exact any_mapM fun _ => any_seq (any_map _ (any_arc n ..)) (any_arc n ..)
  · exact any_mapM fun ⟨_, _⟩ => any_map _ (any_each _ _ fun _ => any_g (fun a => by have := hs a; omega) _)
  · have n : ¬ s := fun a => by have := hs a; omega
    refine any_bind (any_query (q := .fresh _) n) fun o => ?_
    rcases o with _ | u
    · exact onlyP_halt (absurd · n)
    · refine any_bind (any_query (q := .filled _) n) fun _ => ?_
      split_ifs
      exacts [any_map _ (any_each _ _ fun _ => any_g (absurd · n) _), onlyP_halt (absurd · n)]
theorem only_take (K : Kem) (H : Here G) (c p : Bytes) (ht : H.l.task.attempts = 0) (hs : s → 2 ≤ H.l.n ∧ H.l.n ≠ 22) :
    OnlyR s (fun _ H' => H'.l.n = H.l.n + 1 ∧ H'.l.task = H.l.task) (Here.take K c p) H :=
  onlyR_bind (only_head H c p ht) fun y H' ⟨a, b, e⟩ => by
    have := only_tail (s := s) K H' y (a ▸ hs)
    rwa [b, e] at this
theorem only_setup (K : Kem) (d : Duty G) (H : Here G) :
    OnlyR False (fun _ H' => H'.l.n = H.l.n ∧ H'.l.task = H.l.task ∧ H'.l.party = H.l.party) (setup K d) H := by
  unfold setup
  apply get_bind
  refine lift_bind (any_query (q := .fresh _) id) fun u _ => ?_
  rcases u with _ | u
  · exact onlyR_halt nofun
  refine lift_bind (any_foldlM (fun _ _ => any_bind (any_need _) fun _ => any_pure _) _) fun ⟨_, _⟩ _ => ?_
  dsimp only
  split
  · refine lift_bind (any_query (q := .fresh _) id) fun v _ => ?_
    rcases v with _ | v
    · exact onlyP_halt nofun
    · exact onlyP_pure ⟨rfl, rfl, rfl⟩
  · exact onlyP_pure ⟨rfl, rfl, rfl⟩
end Refine.MoulinMajorityFull.Refused
