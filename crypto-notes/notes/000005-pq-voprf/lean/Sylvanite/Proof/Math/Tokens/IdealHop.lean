import Sylvanite.Proof.Math.Tokens.IdealVault
import Sylvanite.Proof.Math.Tokens.VaultFn
import Sylvanite.Proof.Math.Final.Average
/-! The vault of the ideal tokens is the lazy vault. -/
open ENNReal
namespace Sylvanite.Tok.Vault
open Final Final.Model Final.Scheme Client
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {M : Model Q R} {H : ∀ q, R q}

/-- Honest parties that stay related under `H` while a budget of calls lasts give the same law. -/
theorem serve_idx {G σ σ' τ α : Type} {RG : G → Type} {h : ∀ q, σ → Comp Q R (RG q × σ)}
    {h' : ∀ q, σ' → Comp Q R (RG q × σ')} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) {w : G → ℕ}
    (Φ : ℕ → σ → σ' → Prop) (step : ∀ q m s s', Φ (w q + m) s s' →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ m o.2 o'.2) 0 ((h q s).eval H) ((h' q s').eval H))
    {A : M.Adv G RG α} {m} (hA : Calls A w m) {s s'} (hs : Φ m s s') :
    (M.at H e t).run (Prod.fst <$> serve (M := M) h A s : M.Prog α) =
      (M.at H e t).run (Prod.fst <$> serve (M := M) h' A s' : M.Prog α) := by
  rw [Cl.serve_at H e t h A, Cl.serve_at H e t h' A]
  erw [serve_eq_drive (M := M.at H e t), serve_eq_drive (M := M.at H e t), at_run, at_run]
  have := run_lift_idx (ε := 0) (w := fun _ => 0) (v := wCall M w)
    (h := exec (M := M.at H e t) fun q s => hon (h q s)) (h' := exec (M := M.at H e t) fun q s => hon (h' q s))
    (fun m x y => Φ m x.1 y.1 ∧ x.2 = y.2) ?_ (Cost.zero A) hA (s := (s, t)) (t := (s', t)) ⟨hs, rfl⟩
  · have e1 := run_drive (M := M.at H e t) (fun q s => hon (h q s)) A s t
    have e2 := run_drive (M := M.at H e t) (fun q s => hon (h' q s)) A s' t
    erw [run_map, run_map, e1, e2]
    simp only [PMF.map_comp]
    exact close_zero (by simpa [Function.comp_def] using this.close (u := Prod.fst) (v := Prod.fst) fun _ _ e => e.1)
  · rintro (q | q) m ⟨s, u⟩ ⟨s', _⟩ ⟨a, rfl⟩
    · exact Lift.of_map _ _ _ (fun c _ => ⟨rfl, by simpa using a, rfl⟩) _
    · rw [mul_zero]
      refine Lift.map_iff ?_
      erw [at_hon' H e t, at_hon' H e t]
      exact Lift.map_iff ((step q m s s' a).mono (fun _ _ x => ⟨x.1, x.2, rfl⟩) le_rfl)

def bare (v : V) (s : S.Clients) : V := { view v s with ν := [] }

structure IInv (m : ℕ) (v : V) (n : Notes) (s : S.Clients) : Prop where
  refs : v.refs = s.keys.map (Option.map S.cref)
  keys : n.keys = v.refs
  valid : n.valid = v.valid
  notes : n.sess = v.sess.map fun x => (x.ref, x.xs.length)
  len : v.ν.length = v.live.length
  wide : ∀ a ∈ v.ν, a.length = 32
  count : v.sess.length = s.sessions.length
  room : v.sess.length + m ≤ 2 ^ num(digestBits)
  sess : ∀ (j : ℕ) (x : Sess), v.sess[j]? = some x → x.alive = false ∧ s.sessions[j]? = some none ∨
    x.alive = true ∧ ∃ y, s.sessions[j]? = some (some y)
  recs : ∀ (h : ℕ) (r : Rec), v.recs h = some r → ∃ (j : ℕ) (x : Sess), v.sess[j]? = some x ∧ r.ref = x.ref ∧ r.out = be num(digestBytes) j

def IRel (m : ℕ) (a : V × Notes × S.Clients) (b : V × Refs × S.Clients) : Prop :=
  b = (bare a.1 a.2.2, a.1.refs, a.2.2) ∧ IInv m a.1 a.2.1 a.2.2

variable {m : ℕ} {v : V} {n : Notes} {s : S.Clients}

theorem IInv.close (I : IInv m v n s) (i) : IInv m (v.close i) n s :=
  { I with
    len := by simp [V.close, I.len]
    wide := fun a ha => by
      rcases List.mem_or_eq_of_mem_set ha with h | rfl
      exacts [I.wide a h, by simp [zero]] }

theorem fold_be {j} (h : j < 2 ^ num(digestBits)) : (be num(digestBytes) j).foldl (fun n c => 256 * n + c.toNat) 0 = j := by
  have := beVal_be num(digestBytes) j (by rwa [show 256 = 2 ^ 8 from rfl, ← pow_mul])
  rw [beVal] at this
  simpa only [mul_comm] using this

theorem IInv.fresh (I : IInv m v n s) {i r} (h : v.hidden i = some r) :
    (freshOf S n r).eval H = (coin law >>= auth S id true (bare v s) (blank r)).eval H := by
  unfold V.hidden at h
  split_ifs at h with c
  obtain ⟨j, x, a, b, d⟩ := I.recs i r h
  have hj : j < 2 ^ num(digestBits) := by have := (List.getElem?_eq_some_iff.1 a).1; have := I.room; omega
  have e : (n.sess.getD j ([], 0)).1 = r.ref := by simp [I.notes, List.getD, a, b]
  simp only [freshOf, Tok.fresh, d, fold_be hj, e, law, eval_map, eval_bind, eval_coin, PMF.bind_map, PMF.map_bind,
    Function.comp_def, auth, if_true, id, ideal, bare, view, blank, I.valid]
  congr 1; funext u
  generalize List.ofFn u = u
  cases v.valid.lookup r.ref <;> simp [PMF.pure_map, inpBytes, Token.input, PMF.map, Function.comp_def]

theorem blankInput_bytes (x : Inp ℕ) {ν : Bytes} (h : ν.length = 32) : blankInput (inpBytes x ν) = dummy x := by
  simp only [blankInput, dummy, inpBytes, zero, List.length_append, List.length_replicate, h]

theorem istep_load (L : Laws S H) (lim full data ref) (I : IInv m v n s) :
    Lift (fun o o' => o.1 = o'.1 ∧ IRel m o.2 o'.2) 0 ((load (leftOf (blankBe S lim)) full data ref v (n, s)).eval H)
      ((load (lrBe S true) full data ref (bare v s) (v.refs, s)).eval H) := by
  have e : ∀ l, S.clients ⊤ (.load l) s = S.clients lim (.load l) s := by rintro (_ | _) <;> rfl
  simp only [load, leftOf, blankBe, lrBe, map_map', e]
  refine lift_same _ _ _ fun o hm => ?_
  obtain ⟨k, h1, h2, h3, h4, h5, h6, h7, h8⟩ := may_load L rfl hm
  have hk : (o.1.2.map fun _ => ref) = k.map S.cref := by rw [h1]; cases k <;> simp_all
  refine ⟨rfl, by simp only [bare, view, h8, hk, ← h1], ⟨?_, ?_, ?_, I.notes, I.len, I.wide, h6 ▸ I.count, I.room,
    h6 ▸ I.sess, I.recs⟩⟩
  · simp [h3, hk, I.refs]
  · simp only [I.keys, hk]; rw [h1]
  · simp only [I.valid, h1]
    cases full <;> cases k <;> simp_all

theorem istep_start (lim k tag xs) (I : IInv (1 + m) v n s) :
    Lift (fun o o' => o.1 = o'.1 ∧ IRel m o.2 o'.2) 0 ((start (leftOf (blankBe S lim)) k tag xs v (n, s)).eval H)
      ((start (lrBe S true) k tag xs (bare v s) (v.refs, s)).eval H) := by
  have e1 : (bare v s).refs = v.refs := rfl
  have e2 : (bare v s).live = v.live := rfl
  have I' : IInv m v n s := { I with room := by have := I.room; omega }
  unfold start
  rw [e1, e2]
  cases hr : v.refs.getD k none with
  | none => exact Lift.pure ⟨rfl, rfl, I'⟩
  | some ref =>
    dsimp only
    split_ifs with c
    swap; · exact Lift.pure ⟨rfl, rfl, I'⟩
    have hk : ∃ ck, s.keys[k]? = some (some ck) ∧ S.cref ck = ref := by
      rw [I.refs, List.getD, List.getElem?_map] at hr
      rcases h : s.keys[k]? with _ | _ | ck <;> simp_all
    obtain ⟨ck, hk, rfl⟩ := hk
    have fair : Fair v.refs k k (xs.map (bare v s).real) (xs.map dummy) :=
      ⟨by rw [hr]; rfl, rfl, by simp [SameLengths, dummy, V.real, bare, Function.comp_def]⟩
    have bl : (xs.map v.real).map blankInput = xs.map dummy := by
      rw [List.map_map]
      refine List.map_congr_left fun x hx => blankInput_bytes x ?_
      rw [List.getD, List.getElem?_eq_getElem (I.len ▸ c x hx)]
      exact I.wide _ (List.getElem_mem _)
    simp only [leftOf, blankBe, lrBe, fair, not_true, if_false, map_map']
    erw [bl, if_pos rfl, if_pos rfl]
    refine lift_same _ _ _ fun o hm => ?_
    obtain ⟨y, h1, h2⟩ := may_start hk hm
    refine ⟨rfl, by simp only [bare, view, h2], ?_⟩
    rw [h2, h1]
    refine ⟨I.refs, I.keys, I.valid, by simp [I.notes, I.keys, -List.getD_eq_getElem?_getD, hr], I.len, I.wide,
      by simp [I.count], by have := I.room; simp; omega, fun j x hx => ?_, fun h r e => ?_⟩
    · dsimp only at hx ⊢
      by_cases hj : j < v.sess.length
      · rw [List.getElem?_append_left hj] at hx
        rw [List.getElem?_append_left (I.count ▸ hj)]
        exact I.sess j x hx
      · have hj' : j = v.sess.length := by
          have := (List.getElem?_eq_some_iff.1 hx).1; simp at this; omega
        subst hj'
        simp at hx; subst hx
        rw [I.count]
        cases y <;> simp
    · obtain ⟨j, x, a, b⟩ := I.recs h r e
      exact ⟨j, x, by dsimp only; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a], b⟩

theorem istep_finish (lim j resp) (I : IInv m v n s) :
    Lift (fun o o' => o.1 = o'.1 ∧ IRel m o.2 o'.2) 0
      ((finish (leftOf (blankBe S lim)) false ⊤ j resp v (n, s)).eval H)
      ((finish (lrBe S true) true lim j resp (bare v s) (v.refs, s)).eval H) := by
  have e1 : (bare v s).sess = v.sess := rfl
  have e2 : (bare v s).rej = s.rejected := rfl
  have rej : ∀ k, IInv m { v with rej := k } n s := fun _ => { I with }
  unfold finish
  rw [e1, e2]
  cases hj : v.sess[j]? with
  | none => exact Lift.pure ⟨rfl, rfl, I⟩
  | some x =>
    simp only [top_le_iff, ENat.natCast_ne_top, and_false, if_false, Bool.false_eq_true, if_true, leftOf, blankBe, lrBe,
      map_map']
    rcases I.sess j x hj with ⟨a, b⟩ | ⟨a, ⟨y, st⟩, c⟩
    · simp only [a, clients, b, Bool.false_eq_true, false_and, if_false, map_def, pure_def, pure_bind', eval_pure]
      exact Lift.pure ⟨rfl, rfl, rej _⟩
    · by_cases hl : lim ≤ s.rejected
      · simp only [a, clients, c, hl, true_and, if_true, map_def, pure_def, pure_bind', eval_pure]
        exact Lift.pure ⟨rfl, rfl, rej _⟩
      have e : S.clients lim (.finish j resp) s = S.clients ⊤ (.finish j resp) s := by
        simp [clients, c, hl]
      simp only [a, hl, and_false, if_false, e, true_and]
      refine lift_same _ _ _ fun o hm => ?_
      obtain ⟨l, out, st', -, rfl⟩ := may_finish c hm
      have hs : ∀ (j' : ℕ) (x' : Sess), v.sess[j']? = some x' →
          x'.alive = false ∧ (s.sessions.set j (some (y, st')))[j']? = some none ∨
          x'.alive = true ∧ ∃ y', (s.sessions.set j (some (y, st')))[j']? = some (some y') := by
        intro j' x' h'
        by_cases hh : j = j'
        · subst hh
          obtain rfl : x = x' := Option.some.inj (hj.symm.trans h')
          exact .inr ⟨a, _, List.getElem?_set_self (List.getElem?_eq_some_iff.1 c).1⟩
        · rw [List.getElem?_set_ne hh]; exact I.sess j' x' h'
      cases out with
      | none => exact ⟨rfl, rfl, I.1, I.2, I.3, I.4, I.5, I.6, by simp [I.count], I.8, hs, I.10⟩
      | some ys =>
        have ln : (n.sess.getD j ([], 0)).2 = x.xs.length := by simp [I.notes, List.getD, hj]
        rw [ln]
        refine ⟨by simp, ?_, I.1, I.2, I.3, I.4, I.5, I.6, by simp [I.count], I.8, hs, fun h r hr => ?_⟩
        · have : (bare v s).note x (x.xs.map fun _ => []) =
              fun h => (v.note x (List.replicate x.xs.length (be num(digestBytes) j)) h).map blank :=
            funext (note_view v s x (by simp))
          simp only [Option.map_some, Option.elim_some, this]; rfl
        · simp only [Option.map_some, Option.elim_some, V.note] at hr
          split at hr
          · rename_i p hp
            cases hr
            exact ⟨j, x, hj, rfl, List.eq_of_mem_replicate (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2⟩
          · exact I.recs h r hr

theorem istep (L : Laws S H) (lim q m a a') (h : IRel (VQ.wStart q + m) a a') :
    Lift (fun o o' => o.1 = o'.1 ∧ IRel m o.2 o'.2) 0
      ((idealParty S lim q a).eval H) ((lazyParty S lim false q a').eval H) := by
  obtain ⟨v, n, s⟩ := a
  obtain ⟨rfl, I⟩ := h
  dsimp only at I
  have I' : IInv m v n s := { I with room := by have := I.room; omega }
  have hv : ∀ i, (bare v s).hidden i = (v.hidden i).map blank := hidden_view v s
  cases q <;> simp only [idealParty, lazyParty, eager]
  case load => exact istep_load L _ _ _ _ I'
  case alloc k =>
    rw [eval_map, eval_coin]
    refine Lift.map_left (Lift.of_forall fun l hl b hb => ?_)
    have d := draw_support _ _ hl
    obtain rfl : b = _ := by simpa using hb
    exact ⟨trivial, rfl, { I' with
      len := by simp [I.len, d.1]
      wide := fun a ha => (List.mem_append.1 ha).elim (I.wide a) (d.2 a) }⟩
  case start => exact istep_start _ _ _ _ I
  case finish => exact istep_finish _ _ _ I'
  case reveal i =>
    rw [hv]
    cases hr : v.hidden i with
    | none => exact Lift.pure ⟨rfl, rfl, I'⟩
    | some r =>
      have := I'.fresh (H := H) hr
      simp only [Option.map_some, eval_map, eval_bind, this, PMF.map_bind]
      exact Lift.bind_same _ fun u _ => Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, I'.close i⟩
  case pair i i' =>
    rw [hv, hv]
    rcases hr : v.hidden i with _ | r
    · exact Lift.pure ⟨rfl, rfl, I'⟩
    rcases hr' : v.hidden i' with _ | r'
    · exact Lift.pure ⟨rfl, rfl, I'⟩
    have e : (blank r).Same (blank r') ↔ r.Same r' := Iff.rfl
    simp only [Option.map_some, e]
    by_cases c : i ≠ i' ∧ r.Same r'
    · rw [if_pos c, if_pos c]
      simp only [eval_bind, eval_map, I'.fresh hr, I'.fresh hr', eval_coin, PMF.bind_bind, PMF.map_bind,
        Bool.false_eq_true, if_false, pure_def, eval_pure, PMF.pure_map]
      refine Lift.bind_same _ fun u _ => ?_
      rw [PMF.bind_comm]
      exact Lift.bind_same _ fun _ _ => Lift.bind_same _ fun _ _ => Lift.bind_same _ fun _ _ =>
        Lift.pure ⟨rfl, rfl, (I'.close i).close i'⟩
    · rw [if_neg c, if_neg c]; exact Lift.pure ⟨rfl, rfl, I'⟩

theorem hop_ideal {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok) (hL : ∀ H, ok H → Laws S H) : HopIdeal S M := by
  intro lim b A m hA hm
  have : lazyParty S lim b = lazyParty S lim false := by cases b; exacts [rfl, (lazy_sym S lim).symm]
  rw [lazy_eq, this]
  exact hM.run_eq fun H o _ e t => serve_idx e t IRel (istep (hL H o) lim) hA
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp, rfl, by simpa using hm, by simp, by simp⟩

end Sylvanite.Tok.Vault
