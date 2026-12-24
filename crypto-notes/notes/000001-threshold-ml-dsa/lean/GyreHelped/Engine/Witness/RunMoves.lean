import GyreHelped.Engine.Witness.RunLock
/-! # The moves of one helper

The moves that `Fam` asks for, in key generation (`keyFam`) and in a signing batch (`signFam`), when no helper is corrupt and
the coin hash answers `c₀` everywhere. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField}
variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {c₀ : Ext Fq}

theorem lanesOf_ofFn {κ : ℕ} (o : List (Fin κ → Fq)) : (o.map List.ofFn).map lanesOf = o := by
  rw [List.map_map]
  refine (List.map_congr_left fun u _ => _root_.funext fun s => ?_).trans (List.map_id _)
  simp [lanesOf, List.getD_eq_getElem?_getD]

theorem zip_fst_snd (v : List (Fq × ℕ)) : (v.map (·.1)).zip (v.map (·.2)) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [ih]

/-! ## Key generation -/

section Key
variable {s : State p L} {n : ℕ} {x : Proc p 1} {j : Fin p.M} (hx : s.keys[n]? = some x) (hp : x.party = .inl j)
  (hh : x.halted = false)
include hx hp hh

theorem key_deal {r c : ℕ} {k} (hc : x.keyAt E sl ω x.view = .deal r c k) :
    ∃ y, Can O (answer H E sl ω (.deal (.inr n) 0) s) (y, { s with keys := (s.keys.set n
      { x with view := x.view ++ [.dealt], dealNamed := x.dealNamed ++ [0], counts := x.counts ++ [⟨r, c⟩] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh]; rfl⟩
theorem key_take {k} (got : Role p → List Fq) (hc : x.keyAt E sl ω x.view = .take k) :
    ∃ y, Can O (answer H E sl ω (.take (.inr n) 0 got) s) (y, { s with keys := (s.keys.set n
      { x with view := x.view ++ [.taken], takeNamed := x.takeNamed ++ [0], got := x.got ++ [got] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh]; rfl⟩
theorem key_shown {v k} (o : List (Fin 1 → Fq)) (hc : x.keyAt E sl ω x.view = .show v k) (ho : o.length = v.length) :
    ∃ y, Can O (answer H E sl ω (.shown (.inr n) (o.map List.ofFn)) s) (y, { s with keys := (s.keys.set n
      { x with view := x.view ++ [.shown o] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh, List.length_map, ho, lanesOf_ofFn]; rfl⟩
theorem key_say {k} (hc : x.keyAt E sl ω x.view = .echo k) :
    ∃ y l, Can O (answer H E sl ω (.echo (.inr n)) s) (y, { s with keys := s.keys.set n x, said := (j, .keyEcho x.run x.view) :: l }) ∧
      (∀ e ∈ s.said, e ∈ l) ∧ (p.settingA = false → (∃ o, k = .pass o) → ∀ i, (j, .toHolder x.run x.view i) ∈ l) := by
  by_cases h : p.settingA = false ∧ ∃ o, k = .pass o
  · obtain ⟨hA, o, rfl⟩ := h
    refine ⟨_, _, by simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh, hA]; rfl, ?_, ?_⟩
    · intro e he; simp [he]
    · intro _ _ i; simp
  · refine ⟨[], s.said, ?_, fun _ h => h, fun a b => (h ⟨a, b⟩).elim⟩
    by_cases hA : p.settingA = true
    · cases k <;> (simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh, hA]; rfl)
    · cases k with
      | pass o => exact (h ⟨by simpa using hA, o, rfl⟩).elim
      | _ => simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh]; rfl
theorem key_pass {k} (hc : x.keyAt E sl ω x.view = .echo k) (hs : ∀ a, (a, .keyEcho x.run x.view) ∈ s.said) :
    ∃ y, Can O (answer H E sl ω (.pass (.inr n)) s) (y, { s with keys := (s.keys.set n
      { x with view := x.view ++ [.echoed] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh, hs, implies_true]; rfl⟩
theorem key_lists {v k} {Ls : Fin p.M → List Fq} (hc : x.keyAt E sl ω x.view = .list v k) (hL : Opens j v Ls) :
    ∃ y, Can O (answer H E sl ω (.lists (.inr n) Ls) s) (y, { s with keys := (s.keys.set n
      { x with view := x.view ++ [.listed (polysOf p.M v.length Ls)] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh, hL]; rfl⟩
theorem key_toss {t k} (hO : ∀ z, O (.coin z) = c₀) (hc : x.keyAt E sl ω x.view = .coin t k) :
    ∃ y, Can O (answer H E sl ω (.toss (.inr n)) s) (y, { s with keys := (s.keys.set n
      { x with view := x.view ++ [.coin c₀] }) }) :=
  ⟨_, by
    simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh]
    rw [← hO (.inr (x.run, Input.hashed x.view), t)]; rfl⟩
theorem key_send {v k} (hc : x.keyAt E sl ω x.view = .sealed v k) :
    ∃ y b, Can O (answer H E sl ω (.send (.inr n)) s)
      (y, { s with keys := s.keys.set n x, said := (j, .sealed x.run x.view (v.map (·.1))) :: s.said, born := b }) ∧
      ((x.run ∈ s.born ∧ b = s.born) ∨ (x.run ∉ s.born ∧ b = s.born ++ [x.run])) := by
  by_cases hb : x.run ∈ s.born
  · exact ⟨_, _, by simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh, hb]; rfl, .inl ⟨hb, rfl⟩⟩
  · exact ⟨_, _, by simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh, hb]; rfl, .inr ⟨hb, rfl⟩⟩
theorem key_sealed {v k} {Ls : Fin p.M → List Fq} (hc : x.keyAt E sl ω x.view = .sealed v k) (hL : Opens j v Ls)
    (hs : ∀ a, (a, .sealed x.run x.view (Ls a)) ∈ s.said) :
    ∃ y, Can O (answer H E sl ω (.sealed (.inr n) Ls) s) (y, { s with keys := (s.keys.set n
      { x with view := x.view ++ [.sealed (polysOf p.M v.length Ls)] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hc, stepPlan, hh, zip_fst_snd, hL, hs, implies_true]; rfl⟩
end Key

/-- What the moves of key generation in run `r` keep: all but the processes of key generation, the log and the runs that count, to
which they add `r` alone; and the processes off the places `idx`. -/
def KeyFrame (idx : Fin p.M → ℕ) (r : Run p) (s s' : State p L) : Prop :=
  s' = { s with keys := s'.keys, said := s'.said, born := s'.born } ∧
    (s'.born = s.born ∨ (r ∉ s.born ∧ s'.born = s.born ++ [r])) ∧ s'.keys.length = s.keys.length ∧
    ∀ n, (∀ j, idx j ≠ n) → s'.keys[n]? = s.keys[n]?

variable (E sl ω) in
/-- The helpers' processes of key generation in run `r`, at the places `idx`. -/
def keyPlaces (idx : Fin p.M → ℕ) (r : Run p) : Places p L 1 (KeyOut p L sl) where
  get s := s.keys
  idx := idx
  base j := Proc.start (.inl j) r 0 (fun _ => 0, 0)
  node j R := (withRec (Proc.start (.inl j) r 0 (fun _ => 0, 0)) R).keyAt E sl ω R.V
  echo := .keyEcho r
  sealOf := .sealed r
  Frame := KeyFrame idx r
  B s := r ∈ s.born
  Last j W s := p.settingA = false → ∀ i, (j, .toHolder r W i) ∈ s.said

theorem keyFrame_set {idx : Fin p.M → ℕ} {r : Run p} {s : State p L} (j : Fin p.M) (x : Proc p 1) (l : Log p) {b : List (Run p)}
    (hb : b = s.born ∨ (r ∉ s.born ∧ b = s.born ++ [r])) :
    KeyFrame idx r s { s with keys := s.keys.set (idx j) x, said := l, born := b } :=
  ⟨rfl, hb, by simp, fun _ hn => List.getElem?_set_ne (hn j)⟩

theorem keyFam (hO : ∀ z, O (.coin z) = c₀) {idx : Fin p.M → ℕ} (hi : Injective idx) (r : Run p) :
    Fam O H E sl ω c₀ (keyPlaces E sl ω idx r) where
  inj := hi
  refl s := ⟨rfl, .inl rfl, rfl, fun _ _ => rfl⟩
  trans s s' s'' h h' := by
    refine ⟨by rw [h'.1, h.1], ?_, h'.2.2.1.trans h.2.2.1, fun n hn => (h'.2.2.2 n hn).trans (h.2.2.2 n hn)⟩
    rcases h.2.1 with a | ⟨a, a'⟩ <;> rcases h'.2.1 with b | ⟨b, b'⟩
    · exact .inl (b.trans a)
    · exact .inr ⟨a ▸ b, a ▸ b'⟩
    · exact .inr ⟨a, b.trans a'⟩
    · exact (b (by simp [a'])).elim
  keepB s s' h hb := by
    rcases h.2.1 with a | ⟨a, -⟩
    · show r ∈ s'.born
      rw [a]; exact hb
    · exact (a hb).elim
  keepLast j V s s' h hl hA i := h.2.2 _ (hl hA i)
  deal s j R _ _ _ hx hc := let ⟨_, h⟩ := key_deal (O := O) (H := H) hx rfl rfl hc
    ⟨_, ⟨.one _ h, keyFrame_set j _ _ (.inl rfl), fun _ h => h⟩, rfl⟩
  take s j R _ got hx hc := let ⟨_, h⟩ := key_take (O := O) (H := H) hx rfl rfl got hc
    ⟨_, ⟨.one _ h, keyFrame_set j _ _ (.inl rfl), fun _ h => h⟩, rfl⟩
  shown s j R _ _ o hx hc ho := let ⟨_, h⟩ := key_shown (O := O) (H := H) hx rfl rfl o hc ho
    ⟨_, ⟨.one _ h, keyFrame_set j _ _ (.inl rfl), fun _ h => h⟩, rfl⟩
  say s j R _ hx hc := let ⟨_, _, h, h', h''⟩ := key_say (O := O) (H := H) hx rfl rfl hc
    ⟨_, ⟨⟨.one _ h, keyFrame_set j _ _ (.inl rfl), fun e he => List.mem_cons_of_mem _ (h' e he)⟩, rfl⟩, List.mem_cons_self,
      fun e hA i => List.mem_cons_of_mem _ (h'' hA e i)⟩
  pass s j R _ hx hc hs := let ⟨_, h⟩ := key_pass (O := O) (H := H) hx rfl rfl hc hs
    ⟨_, ⟨.one _ h, keyFrame_set j _ _ (.inl rfl), fun _ h => h⟩, rfl⟩
  lists s j R _ _ _ hx hc hL := let ⟨_, h⟩ := key_lists (O := O) (H := H) hx rfl rfl hc hL
    ⟨_, ⟨.one _ h, keyFrame_set j _ _ (.inl rfl), fun _ h => h⟩, rfl⟩
  toss s j R _ _ hx hc := let ⟨_, h⟩ := key_toss (H := H) hx rfl rfl hO hc
    ⟨_, ⟨.one _ h, keyFrame_set j _ _ (.inl rfl), fun _ h => h⟩, rfl⟩
  send s j R _ _ hx hc := by
    obtain ⟨_, b, h, hb⟩ := key_send (O := O) (H := H) hx rfl rfl hc
    refine ⟨_, ⟨⟨.one _ h, keyFrame_set j _ _ (hb.imp_left And.right), fun e he => List.mem_cons_of_mem _ he⟩, rfl⟩,
      List.mem_cons_self, ?_⟩
    rcases hb with ⟨a, rfl⟩ | ⟨-, rfl⟩
    · exact a
    · exact List.mem_append_right _ List.mem_cons_self
  sealed s j R _ _ _ hx hc hL hs := let ⟨_, h⟩ := key_sealed (O := O) (H := H) hx rfl rfl hc hL hs
    ⟨_, ⟨.one _ h, keyFrame_set j _ _ (.inl rfl), fun _ h => h⟩, rfl⟩

/-! ## A signing batch -/

section Sign
variable {s : State p L} {n : ℕ} {x : Proc p p.κ} {j : Fin p.M} {ns : Fin p.M → Nonce p} (hx : s.batches[n]? = some x)
  (hp : x.party = .inl j) (hn : x.nonces = some ns) (hh : x.halted = false)
include hx hp hn hh

theorem sign_deal {r c : ℕ} {k} (hc : x.signAt E ω x.view = .deal r c k) :
    ∃ y, Can O (answer H E sl ω (.deal (.inl n) 0) s) (y, { s with batches := (s.batches.set n
      { x with view := x.view ++ [.dealt], dealNamed := x.dealNamed ++ [0], counts := x.counts ++ [⟨r, c⟩] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hn, hc, stepPlan, hh]; rfl⟩
theorem sign_take {k} (got : Role p → List Fq) (hc : x.signAt E ω x.view = .take k) :
    ∃ y, Can O (answer H E sl ω (.take (.inl n) 0 got) s) (y, { s with batches := (s.batches.set n
      { x with view := x.view ++ [.taken], takeNamed := x.takeNamed ++ [0], got := x.got ++ [got] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hn, hc, stepPlan, hh]; rfl⟩
theorem sign_shown {v k} (o : List (Fin p.κ → Fq)) (hc : x.signAt E ω x.view = .show v k) (ho : o.length = v.length) :
    ∃ y, Can O (answer H E sl ω (.shown (.inl n) (o.map List.ofFn)) s) (y, { s with batches := (s.batches.set n
      { x with view := x.view ++ [.shown o] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hn, hc, stepPlan, hh, List.length_map, ho, lanesOf_ofFn]; rfl⟩
theorem sign_say {k} (hc : x.signAt E ω x.view = .echo k) :
    ∃ y, Can O (answer H E sl ω (.echo (.inl n)) s)
      (y, { s with batches := s.batches.set n x, said := (j, .echo ⟨x.run, x.task, ns⟩ x.view) :: s.said }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hn, hc, stepPlan, hh]; rfl⟩
theorem sign_pass {k} (hc : x.signAt E ω x.view = .echo k) (hs : ∀ a, (a, .echo ⟨x.run, x.task, ns⟩ x.view) ∈ s.said) :
    ∃ y, Can O (answer H E sl ω (.pass (.inl n)) s) (y, { s with batches := (s.batches.set n
      { x with view := x.view ++ [.echoed] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hn, hc, stepPlan, hh, hs, implies_true]; rfl⟩
theorem sign_lists {v k} {Ls : Fin p.M → List Fq} (hc : x.signAt E ω x.view = .list v k) (hL : Opens j v Ls) :
    ∃ y, Can O (answer H E sl ω (.lists (.inl n) Ls) s) (y, { s with batches := (s.batches.set n
      { x with view := x.view ++ [.listed (polysOf p.M v.length Ls)] }) }) :=
  ⟨_, by simp only [answer, answerWith, procStep, hx, hp, hn, hc, stepPlan, hh, hL]; rfl⟩
theorem sign_toss {t k} (hO : ∀ z, O (.coin z) = c₀) (hc : x.signAt E ω x.view = .coin t k) :
    ∃ y, Can O (answer H E sl ω (.toss (.inl n)) s) (y, { s with batches := (s.batches.set n
      { x with view := x.view ++ [.coin c₀] }) }) :=
  ⟨_, by
    simp only [answer, answerWith, procStep, hx, hp, hn, hc, stepPlan, hh]
    rw [← hO (.inl (⟨x.run, x.task, ns⟩, Input.hashed x.view), t)]; rfl⟩
end Sign

/-- What the moves of a signing batch keep: all but the batch processes and the log; and the processes off the batch's places. -/
def SignFrame (rid : Rid p) (s s' : State p L) : Prop :=
  s' = { s with batches := s'.batches, said := s'.said } ∧ s'.batches.length = s.batches.length ∧
    ∀ n, (∀ j, (rid.nonces j).val ≠ n) → s'.batches[n]? = s.batches[n]?

/-- A helper's process in the signing batch `rid` under the key `pk`, before it has done anything. -/
def signBase (rid : Rid p) (pk : Rho × Vec 6 Fq) (j : Fin p.M) : Proc p p.κ :=
  { Proc.start (.inl j) rid.run rid.task pk with nonces := some rid.nonces }

variable (E ω) in
/-- The helpers' processes of the signing batch `rid` under the key `pk`. -/
def signPlaces (rid : Rid p) (pk : Rho × Vec 6 Fq) : Places p L p.κ (Fin rid.task.val → Circuit.Out p.κ Fq) where
  get s := s.batches
  idx j := (rid.nonces j).val
  base := signBase rid pk
  node j R := (withRec (signBase rid pk j) R).signAt E ω R.V
  echo := .echo rid
  sealOf _ _ := .echo rid []
  Frame := SignFrame rid
  B _ := True
  Last _ _ _ := True

theorem signFrame_set {rid : Rid p} {s : State p L} (j : Fin p.M) (x : Proc p p.κ) (l : Log p) :
    SignFrame rid s { s with batches := s.batches.set (rid.nonces j).val x, said := l } :=
  ⟨rfl, by simp, fun _ hn => List.getElem?_set_ne (hn j)⟩

theorem sign_not_sealed {rid : Rid p} {pk : Rho × Vec 6 Fq} {j : Fin p.M} {R : Rec p p.κ} {v k}
    (h : (signPlaces E ω rid pk).node j R = .sealed v k) : False := by
  have := Shape.batch_atDegree p.toGeometry (pubAt j) (rid.task.val * Circuit.size p.κ) (rid.task.val * Circuit.shows p.κ)
    ((withRec (signBase rid pk j) R).held ω (.inl (rid.task, rid.nonces)) R.V 0).1
    ((withRec (signBase rid pk j) R).held ω (.inl (rid.task, rid.nonces)) R.V 1).1
    (Circuit.groups (pubAt j) rid.task.val (E pk.1) ((withRec (signBase rid pk j) R).held ω (.inl (rid.task, rid.nonces)) R.V 0).1) R.V
  exact (congrArg (Shape.AtDegree p.D₀) h).mp this

theorem signFam (hO : ∀ z, O (.coin z) = c₀) {rid : Rid p} (hi : Injective rid.nonces) (pk : Rho × Vec 6 Fq) :
    Fam O H E sl ω c₀ (signPlaces E ω rid pk) where
  inj _ _ h := hi (Fin.ext h)
  refl s := ⟨rfl, rfl, fun _ _ => rfl⟩
  trans s s' s'' h h' := ⟨by rw [h'.1, h.1], h'.2.1.trans h.2.1, fun n hn => (h'.2.2 n hn).trans (h.2.2 n hn)⟩
  keepB _ _ _ _ := trivial
  keepLast _ _ _ _ _ _ := trivial
  deal s j R _ _ _ hx hc := let ⟨_, h⟩ := sign_deal (O := O) (H := H) (sl := sl) hx rfl rfl rfl hc
    ⟨_, ⟨.one _ h, signFrame_set j _ _, fun _ h => h⟩, rfl⟩
  take s j R _ got hx hc := let ⟨_, h⟩ := sign_take (O := O) (H := H) (sl := sl) hx rfl rfl rfl got hc
    ⟨_, ⟨.one _ h, signFrame_set j _ _, fun _ h => h⟩, rfl⟩
  shown s j R _ _ o hx hc ho := let ⟨_, h⟩ := sign_shown (O := O) (H := H) (sl := sl) hx rfl rfl rfl o hc ho
    ⟨_, ⟨.one _ h, signFrame_set j _ _, fun _ h => h⟩, rfl⟩
  say s j R _ hx hc := let ⟨_, h⟩ := sign_say (O := O) (H := H) (sl := sl) hx rfl rfl rfl hc
    ⟨_, ⟨⟨.one _ h, signFrame_set j _ _, fun _ he => List.mem_cons_of_mem _ he⟩, rfl⟩, List.mem_cons_self, fun _ => trivial⟩
  pass s j R _ hx hc hs := let ⟨_, h⟩ := sign_pass (O := O) (H := H) (sl := sl) hx rfl rfl rfl hc hs
    ⟨_, ⟨.one _ h, signFrame_set j _ _, fun _ h => h⟩, rfl⟩
  lists s j R _ _ _ hx hc hL := let ⟨_, h⟩ := sign_lists (O := O) (H := H) (sl := sl) hx rfl rfl rfl hc hL
    ⟨_, ⟨.one _ h, signFrame_set j _ _, fun _ h => h⟩, rfl⟩
  toss s j R _ _ hx hc := let ⟨_, h⟩ := sign_toss (H := H) (sl := sl) hx rfl rfl rfl hO hc
    ⟨_, ⟨.one _ h, signFrame_set j _ _, fun _ h => h⟩, rfl⟩
  send _ _ _ _ _ _ hc := (sign_not_sealed hc).elim
  sealed _ _ _ _ _ _ _ hc := (sign_not_sealed hc).elim
end GyreHelped.Engine.Witness
