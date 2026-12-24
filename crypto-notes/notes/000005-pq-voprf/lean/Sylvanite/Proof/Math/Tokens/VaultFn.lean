import Sylvanite.Proof.Math.Tokens.Vault
import Sylvanite.Proof.Math.Final.ClientTools
/-! The hop that replaces the outputs in the vault by the values of the key's function. -/
open ENNReal
namespace Sylvanite.Tok.Vault
open Final Final.Model Final.Scheme Client
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} (H : ∀ q, R q)

open Classical in
/-- The value of `S.fn` under `H`. -/
noncomputable def fnVal (pk r t x : Bytes) : Option Bytes :=
  if h : ∃ o, Gives H (S.fn pk r t x) o then h.choose else none

variable {S H}

theorem gives_fnVal (L : Laws S H) (pk r t x) : Gives H (S.fn pk r t x) (fnVal S H pk r t x) := by
  rw [fnVal, dif_pos (L.fn pk r t x)]; exact (L.fn pk r t x).choose_spec

variable (S H) in
def Agree (pk : Bytes) (a : Accepted) : Prop :=
  a.outputs.length = a.inputs.length ∧ ∀ p ∈ a.inputs.zip a.outputs, fnVal S H pk a.ref a.tag p.1 = some p.2

variable (S H) in
def Bad (s : S.Clients) : Prop := ∃ a ∈ s.accepted, ∃ pk, s.valid.lookup a.ref = some pk ∧ ¬ Agree S H pk a

theorem lookup_grow {l : List (Bytes × Bytes)} {r pk} (h : l.lookup r = some pk) (l') :
    (l ++ l').lookup r = some pk := by rw [List.lookup_append, h]; rfl

theorem judge_false (L : Laws S H) {s : S.Clients} (hb : Bad S H s) (b)
    (m : May H (every (s.accepted.map (S.agrees s.valid))) b) : b = false := by
  classical
  have g : Gives H (every (s.accepted.map (S.agrees s.valid)))
      (s.accepted.all fun a => decide (∃ pk, s.valid.lookup a.ref = some pk ∧ Agree S H pk a)) := by
    refine eval_every fun a _ => ?_
    unfold agrees
    cases e : s.valid.lookup a.ref with
    | none => simp [Gives]
    | some pk =>
      dsimp only
      split_ifs with c
      · simp [Gives, Agree, c]
      · have := eval_every (H := H) (l := a.inputs.zip a.outputs)
          (c := fun io => (decide <| · = some io.2) <$> S.fn pk a.ref a.tag io.1)
          (v := fun io => decide (fnVal S H pk a.ref a.tag io.1 = some io.2)) fun io _ => by
            have := gives_fnVal L pk a.ref a.tag io.1
            simp only [Gives] at this ⊢
            rw [eval_map, this, PMF.pure_map]
        convert this using 1
        rw [not_not] at c
        simp [Agree, c, List.all_eq]
  rw [May, g, PMF.mem_support_pure_iff] at m
  obtain ⟨a, ha, pk, h1, h2⟩ := hb
  rw [m, List.all_eq_false]
  exact ⟨a, ha, by simp [h1, h2]⟩

/-! ### What the clients do -/

theorem may_map {α β} {f : α → β} {c : Comp Q R α} {b} (m : May H (f <$> c) b) : ∃ a, May H c a ∧ f a = b := by
  rw [May, eval_map, PMF.mem_support_map_iff] at m; exact m

theorem may_pure {α} {a b : α} (m : May H (pure a : Comp Q R α) b) : b = a := by simpa [May] using m

theorem may_bind {α β} {f : α → Comp Q R β} {c : Comp Q R α} {b} (m : May H (c >>= f) b) :
    ∃ a, May H c a ∧ May H (f a) b := by
  rw [May, eval_bind, PMF.mem_support_bind_iff] at m; exact m

theorem may_load (L : Laws S H) {lim} {full : Bool} {data ref} {s : S.Clients}
    {o : (List Leak × Option Bytes) × S.Clients} {l} (hl : l = if full then Load.full data (some ref) else .short data ref)
    (m : May H (S.clients lim (.load l) s) o) :
    ∃ k : Option S.CK, o.1.2 = k.map S.cref ∧ (∀ c ∈ k, S.cref c = ref) ∧ o.2.keys = s.keys ++ [k] ∧
      o.2.valid = s.valid ++ (if full = true ∧ k.isSome then [(ref, data)] else []) ∧
      (k.isSome → ref ∈ o.2.valid.map Prod.fst) ∧
      o.2.sessions = s.sessions ∧ o.2.accepted = s.accepted ∧ o.2.rejected = s.rejected := by
  cases full <;> simp only [Bool.false_eq_true, if_false, if_true] at hl <;> subst hl <;> simp only [clients] at m
  · split_ifs at m with c
    · obtain ⟨⟨l, k⟩, h1, h2⟩ := may_bind m
      rw [may_pure h2]
      exact ⟨k, rfl, fun c hc => L.stored _ _ l c (by cases hc; exact h1), rfl, by simp, fun _ => c, rfl, rfl, rfl⟩
    · rw [may_pure m]
      exact ⟨none, rfl, by simp, rfl, by simp, by simp, rfl, rfl, rfl⟩
  · obtain ⟨⟨l, k⟩, h1, h2⟩ := may_bind m
    rw [may_pure h2]
    have : ∀ c ∈ k, S.cref c = ref := fun c hc => L.validate _ _ l c (by cases hc; exact h1)
    refine ⟨k, rfl, this, rfl, ?_, ?_, rfl, rfl, rfl⟩ <;> cases k <;> simp_all

theorem may_start {lim k t xs} {s : S.Clients} {ck} (hk : s.keys[k]? = some (some ck)) {o}
    (m : May H (S.clients lim (.start k t xs) s) o) :
    ∃ y : Option (Bytes × S.St), o.1.2 = y.map Prod.fst ∧
      o.2 = { s with sessions := s.sessions ++ [y.map fun y => ((S.cref ck, t, xs), y.2)] } := by
  simp only [clients, hk, May, eval_bind, PMF.mem_support_bind_iff] at m
  obtain ⟨⟨l, y⟩, -, h2⟩ := m
  simp at h2; subst h2
  exact ⟨y, rfl, rfl⟩

theorem may_finish {j resp} {s : S.Clients} {a st} (hj : s.sessions[j]? = some (some (a, st))) {o}
    (m : May H (S.clients ⊤ (.finish j resp) s) o) :
    ∃ l out st', May H (S.finalize st resp) ((l, out), st') ∧ o = (([l], out), { s with
        sessions := s.sessions.set j (some (a, st'))
        accepted := s.accepted ++ out.toList.map fun y => ⟨a.1, a.2.1, a.2.2, y⟩
        rejected := s.rejected + if out.isSome then 0 else 1 }) := by
  simp only [clients, hj, top_le_iff, ENat.natCast_ne_top, if_false, May, eval_bind, PMF.mem_support_bind_iff] at m
  obtain ⟨⟨⟨l, y⟩, st'⟩, h1, h2⟩ := m
  simp at h2; subst h2
  exact ⟨l, y, st', h1, by simp⟩

theorem clients_grow {lim q} {s : S.Clients} {o} (m : May H (S.clients lim q s) o) :
    s.valid <+: o.2.valid ∧ s.accepted <+: o.2.accepted := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [clients] at m
  · simp only [May, eval_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨_, -, h⟩ := m; simp at h; subst h; simp
  · split_ifs at m
    · simp only [May, eval_bind, PMF.mem_support_bind_iff] at m
      obtain ⟨_, -, h⟩ := m; simp at h; subst h; simp
    · simp [May] at m; subst m; simp
  · split at m
    · simp only [May, eval_bind, PMF.mem_support_bind_iff] at m
      obtain ⟨_, -, h⟩ := m; simp at h; subst h; simp
    · simp [May] at m; subst m; simp
  · split at m
    · split_ifs at m
      · simp [May] at m; subst m; simp
      · simp only [May, eval_bind, PMF.mem_support_bind_iff] at m
        obtain ⟨_, -, h⟩ := m; simp at h; subst h; simp
    · simp [May] at m; subst m; simp

theorem Bad.grow {s s' : S.Clients} (h : Bad S H s) (g : s.valid <+: s'.valid ∧ s.accepted <+: s'.accepted) :
    Bad S H s' := by
  obtain ⟨a, ha, pk, h1, h2⟩ := h
  obtain ⟨⟨l, e⟩, g⟩ := g
  exact ⟨a, g.subset ha, pk, e ▸ lookup_grow h1 l, h2⟩

theorem bad_stays {lim b q} {s : V × S.Clients} (h : Bad S H s.2) {o} (m : May H (realParty S lim b q s) o) :
    Bad S H o.2.2 := by
  obtain ⟨v, s⟩ := s
  cases q <;> simp only [realParty, eager, load, start, finish, auth, leftBe] at m
  case load => obtain ⟨a, m', rfl⟩ := may_map m; exact h.grow (clients_grow m')
  case alloc => obtain ⟨a, m, rfl⟩ := may_map m; exact h
  case start =>
    split at m
    · split_ifs at m
      · obtain ⟨a, m', rfl⟩ := may_map m; exact h.grow (clients_grow m')
      · rw [may_pure m]; exact h
    · rw [may_pure m]; exact h
  case finish =>
    split at m
    · rw [may_pure m]; exact h
    · split_ifs at m
      · rw [may_pure m]; exact h
      all_goals obtain ⟨a, m', rfl⟩ := may_map m; exact h.grow (clients_grow m')
  case reveal =>
    split at m
    · obtain ⟨a, m, rfl⟩ := may_map m; exact h
    · rw [may_pure m]; exact h
  case pair =>
    split at m
    · simp only [Bool.false_eq_true, if_false] at m
      rename_i i i' _ _ r r' _ _
      by_cases c : i ≠ i' ∧ r.Same r'
      · rw [if_pos c] at m
        obtain ⟨_, -, m⟩ := may_bind m
        obtain ⟨_, -, m⟩ := may_bind m
        rw [may_pure m]; exact h
      · rw [if_neg c] at m; rw [may_pure m]; exact h
    · rw [may_pure m]; exact h

/-! ### The relation -/

def blank (r : Rec) : Rec := { r with out := [] }

def view (v : V) (s : S.Clients) : V := { v with recs := fun h => (v.recs h).map blank, rej := s.rejected }

variable (S H) in
structure Inv (v : V) (s : S.Clients) : Prop where
  valid : v.valid = s.valid
  refs : v.refs = s.keys.map (Option.map S.cref)
  known : ∀ r, some r ∈ v.refs → r ∈ s.valid.map Prod.fst
  len : v.ν.length = v.live.length
  wide : ∀ a ∈ v.ν, a.length = 32
  count : v.sess.length = s.sessions.length
  sess : ∀ (j : ℕ) (x : Sess), v.sess[j]? = some x → x.alive = false ∧ s.sessions[j]? = some none ∨
    x.alive = true ∧ x.ref ∈ s.valid.map Prod.fst ∧ ∃ g : Inp ℕ → Bytes, ∃ st,
      s.sessions[j]? = some (some ((x.ref, x.tag, x.xs.map g), st)) ∧
      ∀ y ∈ x.xs, y.nonce < v.live.length ∧ (v.live[y.nonce]? = some true → g y = v.real y)
  recs : ∀ (h : ℕ) (r : Rec), v.recs h = some r → h < v.live.length ∧ ∃ pk, s.valid.lookup r.ref = some pk ∧
    (v.live[h]? = some true → fnVal S H pk r.ref r.tag (inpBytes r.inp (v.ν.getD h zero)) = some r.out)

theorem lift_same {α β γ} {Φ : β → γ → Prop} (c : Comp Q R α) (f : α → β) (g : α → γ)
    (h : ∀ a, May H c a → Φ (f a) (g a)) : Lift Φ 0 ((f <$> c).eval H) ((g <$> c).eval H) := by
  rw [eval_map, eval_map]; exact Lift.of_map _ _ _ h

theorem map_map' {α β γ} (f : α → β) (g : β → γ) (c : Comp Q R α) : g <$> f <$> c = (fun a => g (f a)) <$> c := by
  simp [map_def]

theorem draw_support : ∀ (l : List Bool), ∀ a ∈ (draw l).support, a.length = l.length ∧ ∀ x ∈ a, x.length = 32
  | [], a, h => by simp [draw] at h; simp [h]
  | b :: l, a, h => by
    rw [draw, PMF.mem_support_bind_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have := draw_support l y hy
    have hx : x.length = 32 := by
      cases b
      · simp at hx; simp [hx, zero]
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx; simp
    simpa [this.1, hx] using this.2

theorem Inv.close {v : V} {s : S.Clients} (I : Inv S H v s) (i) : Inv S H (v.close i) s := by
  have keep : ∀ h, (v.close i).live[h]? = some true → v.live[h]? = some true ∧
      (v.close i).ν.getD h zero = v.ν.getD h zero := by
    intro h e
    by_cases c : i = h
    · subst c; simp [V.close, List.getElem?_set] at e
    · simpa [V.close, List.getElem?_set, c, List.getD] using e
  refine ⟨I.valid, I.refs, I.known, by simp [V.close, I.len], fun a ha => ?_, I.count, fun j x hx => ?_, fun h r e => ?_⟩
  · rcases List.mem_or_eq_of_mem_set ha with h | rfl
    exacts [I.wide a h, by simp [zero]]
  · refine (I.sess j x hx).imp_right fun ⟨a, b, g, st, c, d⟩ => ⟨a, b, g, st, c, fun y hy => ⟨by
      simpa [V.close] using (d y hy).1, fun e => ?_⟩⟩
    rw [(d y hy).2 (keep _ e).1, V.real, V.real, (keep _ e).2]
  · obtain ⟨a, pk, b, c⟩ := I.recs h r e
    exact ⟨by simpa [V.close] using a, pk, b, fun e => (keep _ e).2 ▸ c (keep _ e).1⟩

theorem Inv.auth (L : Laws S H) {v : V} {s : S.Clients} (I : Inv S H v s) {i r} (h : v.hidden i = some r) :
    (auth S id true (view v s) (blank r) (v.ν.getD i zero)).eval H = PMF.pure (v.ν.getD i zero, r.out) := by
  unfold V.hidden at h
  split_ifs at h with c
  obtain ⟨-, pk, a, b⟩ := I.recs i r h
  have := gives_fnVal L pk r.ref r.tag (inpBytes r.inp (v.ν.getD i zero))
  rw [b c] at this
  have e : ideal S (view v s).valid (blank r) (v.ν.getD i zero) =
      S.fn pk r.ref r.tag (inpBytes r.inp (v.ν.getD i zero)) := by
    simp only [ideal, view, blank, I.valid, a]
  simp only [Vault.auth, if_true, id, e, eval_map]
  rw [this, PMF.pure_map]; rfl

theorem hidden_view (v : V) (s : S.Clients) (i) : (view v s).hidden i = (v.hidden i).map blank := by
  unfold V.hidden view; dsimp only; split_ifs <;> rfl

theorem note_view (v : V) (s : S.Clients) (x : Sess) {ys : List Bytes} (e : ys.length = x.xs.length) (h) :
    (view v s).note x (x.xs.map fun _ => []) h = (v.note x ys h).map blank := by
  have : x.xs.zip (x.xs.map fun _ => ([] : Bytes)) = (x.xs.zip ys).map (Prod.map id fun _ => []) := by
    apply List.ext_getElem <;> simp [e]
  unfold V.note
  rw [this, List.find?_map]
  have : ((fun p : Inp ℕ × Bytes => decide (p.1.nonce = h)) ∘ Prod.map id fun _ : Bytes => ([] : Bytes)) =
      fun p => decide (p.1.nonce = h) := rfl
  rw [this]
  cases (x.xs.zip ys).find? fun p => decide (p.1.nonce = h) <;> rfl

variable (S H) in
def Rel (a : V × S.Clients) (b : V × Refs × S.Clients) : Prop := b = (view a.1 a.2, a.1.refs, a.2) ∧ Inv S H a.1 a.2

theorem mem_lookup {l : List (Bytes × Bytes)} {r} (h : r ∈ l.map Prod.fst) : ∃ pk, l.lookup r = some pk := by
  rw [← Option.isSome_iff_exists, List.lookup_isSome_iff]
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact ⟨p, hp, by simp⟩

theorem step_load (L : Laws S H) (lim full data ref) {v : V} {s : S.Clients} (I : Inv S H v s) :
    Lift (fun o o' => o.1 = o'.1 ∧ Rel S H o.2 o'.2) 0 ((load (leftBe S lim) full data ref v s).eval H)
      ((load (lrBe S false) full data ref (view v s) (v.refs, s)).eval H) := by
  have e : ∀ l, S.clients ⊤ (.load l) s = S.clients lim (.load l) s := by rintro (_ | _) <;> rfl
  simp only [load, leftBe, lrBe, map_map', e]
  refine lift_same _ _ _ fun o m => ?_
  obtain ⟨k, h1, h2, h3, h4, h5, h6, h7, h8⟩ := may_load L rfl m
  have hk : (o.1.2.map fun _ => ref) = k.map S.cref := by rw [h1]; cases k <;> simp_all
  have sub : ∀ r, r ∈ s.valid.map Prod.fst → r ∈ o.2.valid.map Prod.fst := fun r hr => by
    rw [h4, List.map_append]; exact List.mem_append_left _ hr
  refine ⟨rfl, by simp only [view, h8, hk, ← h1], ⟨?_, ?_, ?_, I.len, I.wide, h6 ▸ I.count, fun j x hx => ?_,
    fun h r e => ?_⟩⟩
  · simp [h4, h1, I.valid]
  · simp [h3, hk, I.refs]
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact sub r (I.known r hr)
    · rw [hk] at hr
      cases k with
      | none => simp at hr
      | some c => simp at hr; rw [hr, h2 c rfl]; exact h5 rfl
  · rw [h6]; exact (I.sess j x hx).imp_right fun ⟨a, b, c⟩ => ⟨a, sub _ b, c⟩
  · obtain ⟨a, pk, b, c⟩ := I.recs h r e
    exact ⟨a, pk, h4 ▸ lookup_grow b _, c⟩

theorem step_alloc (m) {v : V} {s : S.Clients} (I : Inv S H v s) {l} (hl : l ∈ (draw (List.replicate m true)).support) :
    Inv S H { v with ν := v.ν ++ l, live := v.live ++ List.replicate m true } s := by
  have d := draw_support _ _ hl
  have keep : ∀ h, h < v.live.length → (v.live ++ List.replicate m true)[h]? = v.live[h]? ∧
      (v.ν ++ l).getD h zero = v.ν.getD h zero := fun h e =>
    ⟨List.getElem?_append_left e, by simp only [List.getD]; rw [List.getElem?_append_left (I.len ▸ e)]⟩
  refine ⟨I.valid, I.refs, I.known, by simp [I.len, d.1], fun a ha => (List.mem_append.1 ha).elim (I.wide a) (d.2 a),
    I.count, fun j x hx => ?_, fun h r e => ?_⟩
  · refine (I.sess j x hx).imp_right fun ⟨a, b, g, st, c, d⟩ => ⟨a, b, g, st, c, fun y hy => ⟨by
      have := (d y hy).1; simp; omega, fun e => ?_⟩⟩
    have k := keep _ (d y hy).1
    rw [(d y hy).2 (k.1 ▸ e), V.real, V.real, k.2]
  · obtain ⟨a, pk, b, c⟩ := I.recs h r e
    have k := keep _ a
    exact ⟨by simp; omega, pk, b, fun e => k.2 ▸ c (k.1 ▸ e)⟩

theorem step_start (lim k tag xs) {v : V} {s : S.Clients} (I : Inv S H v s) :
    Lift (fun o o' => o.1 = o'.1 ∧ Rel S H o.2 o'.2) 0 ((start (leftBe S lim) k tag xs v s).eval H)
      ((start (lrBe S false) k tag xs (view v s) (v.refs, s)).eval H) := by
  have e1 : (view v s).refs = v.refs := rfl
  have e2 : (view v s).live = v.live := rfl
  have e3 : (view v s).real = v.real := rfl
  unfold start
  rw [e1, e2, e3]
  cases hr : v.refs.getD k none with
  | none => exact Lift.pure ⟨rfl, rfl, I⟩
  | some ref =>
    dsimp only
    split_ifs with c
    swap; · exact Lift.pure ⟨rfl, rfl, I⟩
    have hk : ∃ ck, s.keys[k]? = some (some ck) ∧ S.cref ck = ref := by
      rw [I.refs, List.getD, List.getElem?_map] at hr
      rcases h : s.keys[k]? with _ | _ | ck <;> simp_all
    obtain ⟨ck, hk, rfl⟩ := hk
    have mem : some (S.cref ck) ∈ v.refs := by
      rw [I.refs]; exact List.mem_map.2 ⟨_, List.mem_of_getElem? hk, rfl⟩
    have fair : Fair v.refs k k (xs.map v.real) (xs.map dummy) := by
      refine ⟨by rw [hr]; rfl, rfl, ?_⟩
      simp only [SameLengths, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      have : (v.ν.getD x.nonce zero).length = 32 := by
        have := c x hx
        rw [List.getD, List.getElem?_eq_getElem (I.len ▸ this)]
        exact I.wide _ (List.getElem_mem _)
      simp only [Function.comp, V.real, dummy, inpBytes, List.length_append, List.length_replicate, this]; simp [zero]
    have e : S.clients ⊤ (.start k tag (xs.map v.real)) s = S.clients lim (.start k tag (xs.map v.real)) s := rfl
    simp only [leftBe, lrBe, fair, not_true, if_false, map_map']
    refine lift_same _ _ _ fun o m => ?_
    obtain ⟨y, h1, h2⟩ := may_start hk m
    refine ⟨rfl, by simp only [view, h2], ?_⟩
    rw [h2, h1]
    refine ⟨I.valid, I.refs, I.known, I.len, I.wide, by simp [I.count], fun j x hx => ?_, I.recs⟩
    dsimp only at hx ⊢
    by_cases hj : j < v.sess.length
    · rw [List.getElem?_append_left hj] at hx
      rw [List.getElem?_append_left (I.count ▸ hj)]
      exact I.sess j x hx
    · have hj' : j = v.sess.length := by
        have := (List.getElem?_eq_some_iff.1 hx).1; simp at this; omega
      subst hj'
      simp at hx; subst hx
      rw [I.count]
      cases y with
      | none => exact .inl ⟨rfl, by simp⟩
      | some y => exact .inr ⟨rfl, I.known _ mem, v.real, y.2, by simp, fun y hy => ⟨c y hy, fun _ => rfl⟩⟩

theorem step_finish (L : Laws S H) (lim j resp) {v : V} {s : S.Clients} (I : Inv S H v s) :
    Lift (fun o o' => Bad S H o.2.2 ∨ o.1 = o'.1 ∧ Rel S H o.2 o'.2) 0
      ((finish (leftBe S lim) false ⊤ j resp v s).eval H)
      ((finish (lrBe S false) true lim j resp (view v s) (v.refs, s)).eval H) := by
  have e1 : (view v s).sess = v.sess := rfl
  have e2 : (view v s).rej = s.rejected := rfl
  have rej : ∀ n, Inv S H { v with rej := n } s := fun n => ⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, I.8⟩
  unfold finish
  rw [e1, e2]
  cases hj : v.sess[j]? with
  | none => exact Lift.pure (.inr ⟨rfl, rfl, I⟩)
  | some x =>
    simp only [top_le_iff, ENat.natCast_ne_top, and_false, if_false, Bool.false_eq_true, if_true, leftBe, lrBe, map_map']
    rcases I.sess j x hj with ⟨a, b⟩ | ⟨a, b, g, st, c, d⟩
    · simp only [a, clients, b, Bool.false_eq_true, false_and, if_false, map_def, pure_def, pure_bind', eval_pure]
      exact Lift.pure (.inr ⟨rfl, rfl, rej _⟩)
    · by_cases hl : lim ≤ s.rejected
      · simp only [a, clients, c, hl, true_and, if_true, map_def, pure_def, pure_bind', eval_pure]
        exact Lift.pure (.inr ⟨rfl, rfl, rej _⟩)
      have e : S.clients lim (.finish j resp) s = S.clients ⊤ (.finish j resp) s := by
        simp [clients, c, hl]
      simp only [a, hl, and_false, if_false, e, true_and]
      refine lift_same _ _ _ fun o m => ?_
      obtain ⟨l, out, st', m', rfl⟩ := may_finish c m
      have hs : ∀ (j' : ℕ) (x' : Sess), v.sess[j']? = some x' → x'.alive = false ∧ (s.sessions.set j (some ((x.ref, x.tag, x.xs.map g), st')))[j']? = some none ∨
          x'.alive = true ∧ x'.ref ∈ s.valid.map Prod.fst ∧ ∃ g' : Inp ℕ → Bytes, ∃ st,
          (s.sessions.set j (some ((x.ref, x.tag, x.xs.map g), st')))[j']? = some (some ((x'.ref, x'.tag, x'.xs.map g'), st)) ∧
          ∀ y ∈ x'.xs, y.nonce < v.live.length ∧ (v.live[y.nonce]? = some true → g' y = v.real y) := by
        intro j' x' h'
        by_cases hh : j = j'
        · subst hh
          obtain rfl : x = x' := Option.some.inj (hj.symm.trans h')
          exact .inr ⟨a, b, g, st', List.getElem?_set_self (List.getElem?_eq_some_iff.1 c).1, d⟩
        · rw [List.getElem?_set_ne hh]; exact I.sess j' x' h'
      cases out with
      | none => exact .inr ⟨rfl, rfl, I.1, I.2, I.3, I.4, I.5, by simp [I.count], hs, I.8⟩
      | some ys =>
        obtain ⟨pk, hpk⟩ := mem_lookup b
        by_cases ag : Agree S H pk ⟨x.ref, x.tag, x.xs.map g, ys⟩
        swap; · exact .inl ⟨_, by simp, pk, hpk, ag⟩
        have len : ys.length = x.xs.length := by simpa using ag.1
        refine .inr ⟨?_, ?_, I.1, I.2, I.3, I.4, I.5, by simp [I.count], hs, fun h r hr => ?_⟩
        · simp [len]; exact L.finalize _ _ _ _ _ m'
        · have : (view v s).note x (x.xs.map fun _ => []) = fun h => (v.note x ys h).map blank :=
            funext (note_view v s x len)
          simp only [Option.map_some, Option.elim_some, this]; rfl
        · simp only [Option.elim_some, V.note] at hr
          split at hr
          · rename_i p hp
            cases hr
            have p1 := List.mem_of_find?_eq_some hp
            have p2 : p.1.nonce = h := by simpa using List.find?_some hp
            have p3 := d p.1 (List.of_mem_zip p1).1
            subst p2
            refine ⟨p3.1, pk, hpk, fun e => ?_⟩
            have := ag.2 (g p.1, p.2) (by
              rw [List.zip_map_left]; exact List.mem_map.2 ⟨p, p1, rfl⟩)
            rwa [p3.2 e] at this
          · exact I.recs h r hr

theorem step_all (L : Laws S H) (lim b q a a') (h : Rel S H a a') :
    Lift (fun o o' => Bad S H o.2.2 ∨ o.1 = o'.1 ∧ Rel S H o.2 o'.2) 0
      ((realParty S lim b q a).eval H) ((fnParty S false lim b q a').eval H) := by
  obtain ⟨v, s⟩ := a
  obtain ⟨rfl, I⟩ := h
  dsimp only at I
  cases q <;> simp only [realParty, fnParty, eager]
  case load => exact (step_load L _ _ _ _ I).mono (fun _ _ => .inr) le_rfl
  case alloc m => exact lift_same _ _ _ fun l hl => .inr ⟨trivial, rfl, step_alloc m I (by simpa [May] using hl)⟩
  case start => exact (step_start _ _ _ _ I).mono (fun _ _ => .inr) le_rfl
  case finish => exact step_finish L _ _ _ I
  case reveal i =>
    rw [hidden_view]
    cases hr : v.hidden i with
    | none => exact Lift.pure (.inr ⟨rfl, rfl, I⟩)
    | some r =>
      have := I.auth L hr
      simp only [Option.map_some, eval_map]
      rw [show (view v s).ν = v.ν from rfl, this]
      simp only [Vault.auth, Bool.false_eq_true, if_false, pure_def, eval_pure, PMF.pure_map]
      exact Lift.pure (.inr ⟨rfl, rfl, I.close i⟩)
  case pair i i' =>
    rw [hidden_view, hidden_view]
    rcases hr : v.hidden i with _ | r
    · exact Lift.pure (.inr ⟨rfl, rfl, I⟩)
    rcases hr' : v.hidden i' with _ | r'
    · exact Lift.pure (.inr ⟨rfl, rfl, I⟩)
    have e : (blank r).Same (blank r') ↔ r.Same r' := Iff.rfl
    have a1 := I.auth L hr
    have a2 := I.auth L hr'
    simp only [Option.map_some, e]
    by_cases c : i ≠ i' ∧ r.Same r'
    · rw [if_pos c, if_pos c, show (view v s).ν = v.ν from rfl]
      cases b <;>
      · simp only [Bool.false_eq_true, if_false, if_true, eval_bind, a1, a2, PMF.pure_bind]
        simp only [Vault.auth, Bool.false_eq_true, if_false, pure_def, eval_pure, PMF.pure_bind]
        exact Lift.pure (.inr ⟨rfl, rfl, (I.close i).close i'⟩)
    · rw [if_neg c, if_neg c]; exact Lift.pure (.inr ⟨rfl, rfl, I⟩)

theorem hop_fn {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok) (hL : ∀ H, ok H → Laws S H) : HopFn S M :=
  fun lim b A => Cl.close_bad hM (Rel S) (fun H s => Bad S H s.2) (fun _ _ _ _ h _ m => bad_stays h m)
    (fun H o q s s' h _ => step_all (hL H o) lim b q s s' h) A
    (fun _ _ => ⟨rfl, rfl, rfl, by simp, rfl, by simp, rfl, by simp, by simp⟩)
    (J := fun o => every (o.2.2.accepted.map (S.agrees o.2.2.valid)))
    fun H o _ h b m => judge_false (hL H o) h b m

end Sylvanite.Tok.Vault
