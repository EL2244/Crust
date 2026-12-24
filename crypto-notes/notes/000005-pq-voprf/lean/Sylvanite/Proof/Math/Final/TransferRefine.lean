import Sylvanite.Spec.Math.Final.TransferRefine
import Sylvanite.Proof.Math.Final.Basic
/-!
A scheme that refines another under `H` has the same real world and the same world with clients when the hash function
is `H`, through the relations `Srvs` and `Clis`.
-/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {H : ∀ q, R q} {Leak G σ σ' α β : Type}
  {RG : G → Type}

theorem Model.Fixed.at {τ} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t) : (M.at H e t).Fixed H :=
  fun _ _ => rfl
theorem Model.Fixed.hon (h : M.Fixed H) (c : Comp Q R α) (t : M.σ) :
    (hon c : M.Prog α).run M.step t = (c.eval H).map (·, t) := by
  rw [run_hon, ← eval_eq_run]; congr 1; funext q s; exact h q s

theorem Model.Fixed.run_bind_hon (h : M.Fixed H) (c : M.Prog α) (f : α → Comp Q R β) :
    M.run (c >>= fun a => Model.hon (f a)) = (M.run c).bind fun a => (f a).eval H := by
  simp only [run_def, run_bind, h.hon, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def]
  congr; funext s; congr; funext o; exact PMF.map_id _

theorem Model.Fixed.lift_hon (hM : M.Fixed H) {r : α → β → Prop} {c : Comp Q R α} {c' : Comp Q R β}
    (h : Lift r 0 (c.eval H) (c'.eval H)) (t : M.σ) :
    Lift (fun o o' => r o.1 o'.1 ∧ o.2 = o'.2) 0
      ((Model.hon c : M.Prog α).run M.step t) ((Model.hon c' : M.Prog β).run M.step t) := by
  rw [hM.hon, hM.hon]; exact Lift.map_iff (h.mono (fun _ _ x => ⟨x, rfl⟩) le_rfl)

theorem Model.Fixed.serve_lift (hM : M.Fixed H) {h : ∀ q, σ → Comp Q R (RG q × σ)}
    {h' : ∀ q, σ' → Comp Q R (RG q × σ')} (Φ : σ → σ' → Prop)
    (step : ∀ q s s', Φ s s' →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 ((h q s).eval H) ((h' q s').eval H))
    (A : M.Adv G RG α) {s s'} (hs : Φ s s') (t : M.σ) :
    Lift (fun o o' => o.1.1 = o'.1.1 ∧ Φ o.1.2 o'.1.2 ∧ o.2 = o'.2) 0
      ((serve h A s).run M.step t) ((serve h' A s').run M.step t) := by
  rw [serve_eq_drive, serve_eq_drive]
  exact drive_lift Φ (fun q s s' t b =>
    (hM.lift_hon (step q s s' b) t).mono (fun _ _ x => ⟨x.1.1, x.1.2, x.2⟩) le_rfl) A hs t

theorem Lift.bind0 {α β α' β' : Type} {Φ : α → β → Prop} {Ψ : α' → β' → Prop} {p p'}
    {k : α → PMF α'} {k' : β → PMF β'} (h : Lift Φ 0 p p')
    (hk : ∀ a ∈ p.support, ∀ b, Φ a b → Lift Ψ 0 (k a) (k' b)) :
    Lift Ψ 0 (p.bind k) (p'.bind k') := by
  simpa using h.bind fun a ha b _ => hk a ha b

theorem Lift.eq_of {α β γ : Type} {Φ : α → β → Prop} {p p'} (h : Lift Φ 0 p p') {u : α → γ}
    {v : β → γ} (e : ∀ a b, Φ a b → u a = v b) : p.map u = p'.map v := close_zero (h.close e)

theorem forall₂_get {r : α → β → Prop} {l l'} (h : List.Forall₂ r l l') (i : ℕ) :
    Option.Rel r l[i]? l'[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons h _ ih => cases i; exacts [.some h, ih _]

theorem forall₂_set {r : α → β → Prop} {l l'} (h : List.Forall₂ r l l') (i : ℕ) {a b} (e : r a b) :
    List.Forall₂ r (l.set i a) (l'.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h t ih => cases i; exacts [.cons e t, .cons h (ih _)]

theorem forall₂_snoc {r : α → β → Prop} {l l'} (h : List.Forall₂ r l l') {a b} (e : r a b) :
    List.Forall₂ r (l ++ [a]) (l' ++ [b]) := List.rel_append h (.cons e .nil)

theorem eval_every_append {l l₁ l₂ : List (Comp Q R Bool)}
    (h : (every l₁).eval H = (every l₂).eval H) :
    (every (l ++ l₁)).eval H = (every (l ++ l₂)).eval H := by
  induction l with
  | nil => exact h
  | cons a l ih => simp [every_cons, ih]

namespace Scheme.Refines
variable {S S' : Scheme Q R Leak} (ρ : S.Refines S' H)

/-- Related servers. -/
structure Srvs (s : S.Servers) (s' : S'.Servers) : Prop where
  keys : List.Forall₂ (Option.Rel fun a b => ρ.sk a.1 b.1 ∧ a.2 = b.2) s.keys s'.keys
  masters : s.masters = s'.masters
  drawn : ∀ x ∈ s.masters, x.2 ∈ S.master.support
  labels : s.labels = s'.labels
  sessions : List.Forall₂ (Option.Rel ρ.st) s.sessions s'.sessions

theorem newSeed (src) {s s'} (h : ρ.Srvs s s') :
    Lift (fun o o' => o.1 = o'.1 ∧ (∀ x, o.1 = some x → x ∈ S.seed.support) ∧ ρ.Srvs o.2 o'.2) 0
      ((S.newSeed src s).eval H) ((S'.newSeed src s').eval H) := by
  rcases src with _ | ⟨j, l⟩
  · simp only [Scheme.newSeed, eval_map, eval_coin, ← ρ.consts.2.2.1]
    exact Lift.of_map _ _ _ fun c hc => ⟨rfl, by rintro _ ⟨⟩; exact hc, h⟩
  · simp only [Scheme.newSeed, ← h.labels, ← h.masters, ← ρ.consts.2.2.2.1]
    split_ifs
    · exact Lift.pure ⟨rfl, by simp, h⟩
    · simp only [eval_bind, eval_coin]
      refine Lift.bind_same _ fun ⟨m, ms⟩ ho => ?_
      have hm : m ∈ S.master.support ∧ ∀ x ∈ ms, x.2 ∈ S.master.support := by
        rcases mem_support_ro _ ho with ⟨a, b⟩ | ⟨-, a, b⟩ <;> simp only at a b <;> subst b
        · exact ⟨h.drawn _ (Log.mem_of_get a), h.drawn⟩
        · exact ⟨a, List.forall_mem_cons.2 ⟨a, h.drawn⟩⟩
      obtain ⟨x, hx, e, e'⟩ := ρ.derive m hm.1 l
      simp only [e, e', PMF.pure_bind, pure_def, eval_pure]
      exact Lift.pure ⟨rfl, by rintro _ ⟨⟩; exact hx, h.keys, rfl, hm.2, rfl, h.sessions⟩

theorem request {a b} (h : ρ.sk a b) (pk t xs) :
    Lift (fun o o' => o.1 = o'.1 ∧
        Option.Rel (fun x y => x.1 = y.1 ∧ ρ.st x.2 y.2) o.2 o'.2) 0
      ((S.request a pk t xs).eval H) ((S'.request b pk t xs).eval H) := by
  simp only [Scheme.request, eval_bind, ← (ρ.names a b h).2]
  refine Lift.bind0 (ρ.validate pk _).lift ?_
  rintro ⟨l, o⟩ - ⟨_, o'⟩ ⟨⟨⟩, hc | _⟩
  · simp only [eval_map]
    exact Lift.map_iff ((ρ.blind _ _ t xs hc).lift.mono (fun _ _ x => ⟨by rw [x.1], x.2⟩) le_rfl)
  · exact Lift.pure ⟨rfl, .none⟩

theorem session {a b} (h : ρ.sk a b) (pk t xs) :
    (S.session a pk t xs).eval H = (S'.session b pk t xs).eval H := by
  have : Lift Eq 0 ((S.session a pk t xs).eval H) ((S'.session b pk t xs).eval H) := by
    simp only [Scheme.session, eval_bind]
    refine Lift.bind0 (ρ.request h pk t xs) ?_
    rintro ⟨l, o⟩ - ⟨_, o'⟩ ⟨⟨⟩, @⟨⟨r, st⟩, ⟨_, st'⟩, ⟨⟩, hs⟩ | _⟩
    · simp only [eval_bind, ρ.blindEval a b t r h]
      refine Lift.bind_same _ ?_
      rintro ⟨l₂, _ | resp⟩ -
      · exact Lift.pure rfl
      · simp only [eval_bind]
        refine Lift.bind0 (ρ.finalize _ _ resp hs).lift ?_
        rintro ⟨⟨_, _⟩, _⟩ - ⟨_, _⟩ ⟨⟨⟩, -⟩
        exact Lift.pure rfl
    · exact Lift.pure rfl
  simpa [PMF.map_id] using Lift.eq_of this (u := id) (v := id) fun _ _ => id

theorem onKey {β β'} {r : β → β' → Prop} {s s'} (h : ρ.Srvs s s') (i) {d d'} (hd : r d d')
    {c : S.SK → Bytes → Comp Q R β} {c' : S'.SK → Bytes → Comp Q R β'}
    (hc : ∀ a b pk, ρ.sk a b → Lift r 0 ((c a pk).eval H) ((c' b pk).eval H)) :
    Lift (fun o o' => r o.1 o'.1 ∧ o.2 = s ∧ o'.2 = s') 0
      ((S.onKey s i d c).eval H) ((S'.onKey s' i d' c').eval H) := by
  have := forall₂_get h.keys i
  unfold Scheme.onKey
  generalize s.keys[i]? = x, s'.keys[i]? = y at this
  rcases this with @⟨_, _, @⟨⟨a, pk⟩, ⟨b, _⟩, h1, ⟨⟩⟩ | _⟩ | _
  · simp only [eval_map]
    exact Lift.map_iff ((hc a b pk h1).mono (fun _ _ x => ⟨x, rfl, rfl⟩) le_rfl)
  all_goals exact Lift.pure ⟨hd, rfl, rfl⟩

theorem onKey_eq {β} {s s'} (h : ρ.Srvs s s') (i) (d)
    {c : S.SK → Bytes → Comp Q R β} {c' : S'.SK → Bytes → Comp Q R β}
    (hc : ∀ a b pk, ρ.sk a b → (c a pk).eval H = (c' b pk).eval H) :
    Lift (fun o o' => o.1 = o'.1 ∧ ρ.Srvs o.2 o'.2) 0
      ((S.onKey s i d c).eval H) ((S'.onKey s' i d c').eval H) :=
  (ρ.onKey (r := Eq) h i rfl fun a b pk x => Lift.of_eq (hc a b pk x)).mono
    (fun _ _ ⟨x, y, z⟩ => ⟨x, y ▸ z ▸ h⟩) le_rfl

theorem servers (q) (s s') (h : ρ.Srvs s s') :
    Lift (fun o o' => o.1 = o'.1 ∧ ρ.Srvs o.2 o'.2) 0
      ((S.servers q s).eval H) ((S'.servers q s').eval H) := by
  cases q with
  | key src =>
    simp only [Scheme.servers, eval_bind]
    refine Lift.bind0 (ρ.newSeed src h) ?_
    rintro ⟨_ | x, s⟩ - ⟨_, s'⟩ ⟨⟨⟩, hx, h⟩
    · exact Lift.pure ⟨rfl, { h with keys := forall₂_snoc h.keys .none }⟩
    · simp only [eval_bind]
      refine Lift.bind0 (ρ.keyGen x (hx x rfl)).lift ?_
      rintro ⟨l, k⟩ - ⟨_, k'⟩ ⟨⟨⟩, hk⟩
      refine Lift.pure ⟨?_, { h with keys := forall₂_snoc h.keys hk }⟩
      rcases hk with hk | _
      · simp [hk.2, (ρ.names _ _ hk.1).2]
      · rfl
  | corrupt i =>
    simp only [Scheme.servers]
    exact ρ.onKey_eq h i _ fun a b _ x => by rw [(ρ.names a b x).1]
  | upkeep i =>
    simp only [Scheme.servers]
    exact ρ.onKey_eq h i _ fun a b _ x => by simp [ρ.upkeep a b x]
  | eval i t r =>
    simp only [Scheme.servers]
    exact ρ.onKey_eq h i _ fun a b _ x => by simp [ρ.blindEval a b t r x]
  | value i t y =>
    simp only [Scheme.servers]
    exact ρ.onKey_eq h i _ fun a b _ x => by simp [ρ.evaluate a b t y x]
  | check i t y z =>
    simp only [Scheme.servers]
    exact ρ.onKey_eq h i _ fun a b _ x => by simp [ρ.verify a b t y z x]
  | session i t xs v =>
    simp only [Scheme.servers]
    exact ρ.onKey_eq h i _ fun a b _ x => by simp [ρ.session x]
  | start i t xs =>
    simp only [Scheme.servers, eval_bind]
    refine Lift.bind0 (ρ.onKey h i (r := fun o o' => o.1 = o'.1 ∧
      Option.Rel (fun x y => x.1 = y.1 ∧ ρ.st x.2 y.2) o.2 o'.2) ⟨rfl, .none⟩
      fun a b pk x => ρ.request x pk t xs) ?_
    rintro ⟨⟨l, o⟩, _⟩ - ⟨⟨_, o'⟩, _⟩ ⟨⟨⟨⟩, ho⟩, ⟨⟩, ⟨⟩⟩
    rcases ho with ho | _
    · exact Lift.pure ⟨by simp [ho.1], { h with sessions := forall₂_snoc h.sessions (.some ho.2) }⟩
    · exact Lift.pure ⟨rfl, { h with sessions := forall₂_snoc h.sessions .none }⟩
  | finish j r =>
    have := forall₂_get h.sessions j
    simp only [Scheme.servers]
    generalize s.sessions[j]? = x, s'.sessions[j]? = y at this
    rcases this with @⟨_, _, hs | _⟩ | _
    · simp only [eval_map]
      exact Lift.map_iff ((ρ.finalize _ _ r hs).lift.mono (fun _ _ x =>
        ⟨by rw [x.1], { h with sessions := forall₂_set h.sessions j (.some x.2) }⟩) le_rfl)
    all_goals exact Lift.pure ⟨rfl, h⟩

theorem srvs_init : ρ.Srvs {} {} := ⟨.nil, rfl, by simp, rfl, .nil⟩

/-- Related clients. -/
structure Clis (s : S.Clients) (s' : S'.Clients) : Prop where
  keys : List.Forall₂ (Option.Rel ρ.ck) s.keys s'.keys
  sessions : List.Forall₂ (Option.Rel fun a b => a.1 = b.1 ∧ ρ.st a.2 b.2) s.sessions s'.sessions
  valid : s.valid = s'.valid
  short : s.short = s'.short
  pinned : s.pinned = s'.pinned
  accepted : s.accepted = s'.accepted
  rejected : s.rejected = s'.rejected
  shorten : ∀ v ∈ s.valid, (S.shorten v.2).eval H = (S'.shorten v.2).eval H

theorem clis_init : ρ.Clis {} {} := ⟨.nil, .nil, rfl, rfl, rfl, rfl, rfl, by simp⟩

theorem clients (lim q) (s s') (h : ρ.Clis s s') :
    Lift (fun o o' => o.1 = o'.1 ∧ ρ.Clis o.2 o'.2) 0
      ((S.clients lim q s).eval H) ((S'.clients lim q s').eval H) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · simp only [Scheme.clients, eval_bind]
    refine Lift.bind0 (ρ.validate pk r).lift ?_
    rintro ⟨l, k⟩ hk ⟨_, k'⟩ ⟨⟨⟩, hc | _⟩
    · have e := ρ.cref _ _ hc
      refine Lift.pure ⟨by simp [e], { h with
        keys := forall₂_snoc h.keys (.some hc)
        valid := by simp [e, h.valid]
        pinned := by simp [e, h.pinned]
        shorten := fun v hv => ?_ }⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact h.shorten v hv
      · obtain rfl := List.mem_singleton.1 hv; exact ρ.shorten pk r l _ hk
    · exact Lift.pure ⟨rfl, { h with
        keys := forall₂_snoc h.keys .none
        valid := by simp [h.valid]
        pinned := by simp [h.pinned]
        shorten := by simpa using h.shorten }⟩
  · simp only [Scheme.clients, ← h.valid]
    split_ifs
    · simp only [eval_bind]
      refine Lift.bind0 (ρ.stored sh r).lift ?_
      rintro ⟨l, k⟩ - ⟨_, k'⟩ ⟨⟨⟩, hc | _⟩
      · have e := ρ.cref _ _ hc
        exact Lift.pure ⟨by simp [e], { h with
          keys := forall₂_snoc h.keys (.some hc)
          valid := rfl
          short := by simp [e, h.short]
          pinned := by simp [e, h.pinned] }⟩
      · exact Lift.pure ⟨rfl, { h with
          keys := forall₂_snoc h.keys .none
          valid := rfl
          short := by simp [h.short]
          pinned := by simp [h.pinned] }⟩
    · exact Lift.pure ⟨rfl, { h with keys := forall₂_snoc h.keys .none, valid := rfl }⟩
  · have := forall₂_get h.keys k
    simp only [Scheme.clients]
    generalize s.keys[k]? = x, s'.keys[k]? = y at this
    rcases this with @⟨_, _, hc | _⟩ | _
    · simp only [eval_bind]
      refine Lift.bind0 (ρ.blind _ _ t xs hc).lift ?_
      rintro ⟨l, o⟩ - ⟨_, o'⟩ ⟨⟨⟩, ho | _⟩
      · exact Lift.pure ⟨by simp [ho.1], { h with
          sessions := forall₂_snoc h.sessions (.some ⟨by rw [ρ.cref _ _ hc], ho.2⟩) }⟩
      · exact Lift.pure ⟨rfl, { h with sessions := forall₂_snoc h.sessions .none }⟩
    all_goals exact Lift.pure ⟨rfl, { h with sessions := forall₂_snoc h.sessions .none }⟩
  · have := forall₂_get h.sessions j
    simp only [Scheme.clients]
    generalize s.sessions[j]? = x, s'.sessions[j]? = y at this
    rcases this with @⟨_, _, @⟨⟨a, st⟩, ⟨_, st'⟩, ⟨⟩, hs⟩ | _⟩ | _
    · simp only [← h.rejected]
      split_ifs
      · exact Lift.pure ⟨rfl, h⟩
      · simp only [eval_bind]
        refine Lift.bind0 (ρ.finalize _ _ r hs).lift ?_
        rintro ⟨⟨l, o⟩, u⟩ - ⟨_, u'⟩ ⟨⟨⟩, hu⟩
        exact Lift.pure ⟨rfl, { h with
          sessions := forall₂_set h.sessions j (.some ⟨rfl, hu⟩)
          accepted := by simp [h.accepted]
          rejected := rfl }⟩
    all_goals exact Lift.pure ⟨rfl, h⟩

variable (hM : M.Fixed H)
include hM

theorem serve_servers (A : M.Adv Srv (Srv.Ans Leak) α) :
    Lift (fun o o' => o.1 = o'.1 ∧ ρ.Srvs o.2 o'.2) 0
      (M.run (serve S.servers A {})) (M.run (serve S'.servers A {})) :=
  run_lift_of fun t => (hM.serve_lift _ ρ.servers A ρ.srvs_init t).mono
    (fun _ _ x => ⟨x.1, x.2.1⟩) le_rfl

theorem serve_clients (lim) (A : Env M Leak α) :
    Lift (fun o o' => o.1 = o'.1 ∧ ρ.Clis o.2 o'.2) 0
      (M.run (serve (S.clients lim) A {})) (M.run (serve (S'.clients lim) A {})) :=
  run_lift_of fun t => (hM.serve_lift _ (ρ.clients lim) A ρ.clis_init t).mono
    (fun _ _ x => ⟨x.1, x.2.1⟩) le_rfl

include ρ

theorem real (A : M.Adv Srv (Srv.Ans Leak) α) :
    S.real A = S'.real A := by
  rw [Scheme.real, Scheme.real, run_map', run_map']
  exact Lift.eq_of (ρ.serve_servers hM A) fun _ _ x => x.1

theorem withClients (lim) (A : Env M Leak α) :
    S.withClients lim A = S'.withClients lim A := by
  rw [Scheme.withClients, Scheme.withClients, run_map', run_map']
  exact Lift.eq_of (ρ.serve_clients hM lim A) fun _ _ x => x.1

end Scheme.Refines
end Sylvanite.Final
