import Refine.Freshet.Proof.Links.Watch
/-! # A seal on a new message under the key of one draw -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Common Rust Spec Prepare Classical Function
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono leaves_serve_inv)
open scoped ENNReal
variable [Lock] {Y : Setting} {Q σ α : Type} {R : Q → Type} (E : Env Q R) (B : User Y Q R Unit)

abbrev Sealer (Y : Setting) := (Drawing Y × Option (Bytes × Bytes)) × List (Bytes × Option Bytes)
variable {E B} {h : ℕ}
def sgn (sk : Option Bytes) : (x : Q ⊕ Bytes) → List (Bytes × Option Bytes) → Prog Q R (Two R (fun _ => Option Bytes) x × List (Bytes × Option Bytes))
  | .inl y, log => (·, log) <$> call y
  | .inr m, log => (fun r : Key => let s := sk.bind (Y.O.sign 87 · m r); (s, (m, s) :: log)) <$> sample (unif _)
/-- The host of the reduction, on the signer with the seed o. -/
def signer (h : ℕ) (o : Key) (x : Q ⊕ Call Y) (u : Sealer Y) : Prog Q R (Two R Call.Reply x × Sealer Y) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (beside (R := R) (R' := fun _ : Bytes => Option Bytes) (fun x u => if u.2.isSome then (fun r => (r.1, r.2, u.2)) <$> drawn ideal x u.1
    else sealing h ((Y.O.keygen 87 o).map (·.1)) x u) x u.1).serve (sgn (Y := Y) ((Y.O.keygen 87 o).map (·.2))) u.2
def Forged (o : Key) (t : Sealer Y) : Prop := ∃ f ∈ t.1.2, (∃ k ∈ (Y.O.keygen 87 o).map (·.1), Y.O.verify 87 k f.1 f.2 = true) ∧ (f.1, some f.2) ∉ t.2
/-- Both vaults agree but for the list of keys and the mark of forged seals. -/
def Like (w : Watched Y) (t : Sealer Y) : Prop := t.1.1.1 = { w.1.1 with onces := t.1.1.1.onces, forged := t.1.1.1.forged } ∧ t.1.1.2 = w.1.2 ∧ t.1.2 = none
def Before (h : ℕ) (w : Watched Y) (t : Sealer Y) : Prop := Like w t ∧ t.1.1.1.onces = w.1.1.onces ∧ t.2 = [] ∧ w.2.pks h = none ∧ ¬ w.2.sealed h ∧
  ∀ n, w.1.2[h]? ≠ some (.inl n)
def Since (h : ℕ) (o : Key) (w : Watched Y) (t : Sealer Y) : Prop := let k := Y.O.keygen 87 o
  Like w t ∧ ¬ w.2.sealed h ∧ w.2.pks h = k.map (·.1) ∧ (∀ m σ, (m, some σ) ∈ t.2 → ∃ p ∈ k.map (·.1), (p, m) ∈ w.1.1.sealed) ∧
    ∃ pre post, w.1.2[h]? = some (.inl pre.length) ∧ w.1.1.onces = pre ++ k.toList ++ post ∧ t.1.1.1.onces = pre ++ (k.map fun k => (k.1, [])).toList ++ post
theorem signer_plain {o x} {t : Sealer Y} (e : t.1.2 = none) (c : sealing (R := R) h ((Y.O.keygen 87 o).map (·.1)) x t.1 = (fun r => (r.1, r.2, t.1.2)) <$> drawn ideal x t.1.1) :
    signer (R := R) h o (.inr x) t = (fun r => (r.1, (r.2, none), t.2)) <$> drawn ideal x t.1.1 := by
  simp only [signer, beside, e, Option.isSome_none, Bool.false_eq_true, if_false, c, serve_map, ideal_serve, Functor.map_map]
/-- A call that reads no one-time key. -/
theorem others {x : Call Y} (hx : match x with | .life _ | .«seal» .. | .sealed .. => False | _ => True) {w : Watched Y} {t : Sealer Y} (c : Like w t) (o) :
    signer (R := R) h o (.inr x) t = (fun r => (r.1, (r.2, none), t.2)) <$> drawn ideal x t.1.1 ∧
    Sim (fun r (r' : x.Reply × Sealer Y) => r.1 = r'.1 ∧ Like r.2 r'.2 ∧ r'.2.2 = t.2 ∧ r'.2.1.1.1.onces = t.1.1.1.onces ∧ r.2.1.1.onces = w.1.1.onces ∧ r.2.1.1.sealed = w.1.1.sealed ∧
      r.2.2.pks = w.2.pks ∧ r.2.2.sealed = w.2.sealed ∧ ∀ n, r.2.1.2[h]? = some (.inl n) ↔ w.1.2[h]? = some (.inl n))
      (watch (R := R) ideal x w) ((fun r => (r.1, (r.2, none), t.2)) <$> drawn ideal x t.1.1) := by
  refine ⟨signer_plain c.2.2 (by cases x <;> first | exact hx.elim | rfl), ?_⟩
  obtain ⟨⟨v, L⟩, G⟩ := w
  obtain ⟨⟨⟨v', _⟩, _⟩, log⟩ := t
  obtain ⟨e, rfl, rfl⟩ := c
  dsimp only at e ⊢
  rw [e]
  generalize v'.onces = K, v'.forged = f
  cases x <;> first | exact hx.elim | simp only [watch, drawn, vault, Functor.map_map]
  · split
    · exact Sim.pure ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .rfl⟩
    · simp only [Functor.map_map]
      refine Sim.both _ fun _ => ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, fun n => ?_⟩
      simp only [List.getElem?_append]
      split
      · rfl
      · exact iff_of_false (fun c => by cases List.mem_singleton.1 (List.mem_of_getElem? c)) (by rw [List.getElem?_eq_none (by omega)]; nofun)
  · split
    · simp only [Seen.next, map_pure]; rw [if_pos (by assumption)]
      exact Sim.pure ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .rfl⟩
    · simp only [Functor.map_map, Seen.next, if_neg (show ¬ Refused v _ _ by assumption)]
      exact Sim.both _ fun _ => by refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => .rfl⟩ <;> trivial
  · rename_i e _ _
    rw [show Vault.key { v with onces := K, forged := f } e = v.key e from rfl]
    cases v.key e <;> exact Sim.pure ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .rfl⟩
  all_goals exact Sim.pure (by refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => .rfl⟩ <;> trivial)
theorem forged_stays (o x) (t : Sealer Y) (c : Forged o t) : Leaves (Forged o ·.2) (signer (R := R) h o x t) := by
  rcases x with z | x
  · simp only [signer, beside, serve_map, serve_call, sgn, Functor.map_map]; exact leaves_map _ fun _ => c
  · obtain ⟨f, hf, c⟩ := c
    simp only [signer, beside, Option.isSome_of_mem hf, if_true, serve_map, ideal_serve, Functor.map_map]
    exact leaves_map _ fun _ => ⟨f, hf, c⟩
theorem since_step (o x) (w : Watched Y) (t : Sealer Y) (c : Since h o w t) :
    Sim (fun r r' => Forged o r'.2 ∨ r.1 = r'.1 ∧ Since h o r.2 r'.2) (onto (watch (R := R) ideal) x w) (signer h o x t) := by
  obtain ⟨like, ns, pk, log, pre, post, at', o1, o2⟩ := c
  rcases x with z | x
  · simp only [signer, beside, serve_map, serve_call, sgn, Functor.map_map, onto]
    exact Sim.both _ fun _ => .inr ⟨rfl, like, ns, pk, log, pre, post, at', o1, o2⟩
  by_cases hx : match x with | .life _ | .«seal» .. | .sealed .. => False | _ => True
  · rw [(others hx like o).1]
    exact (others hx like o).2.mono fun r r' ⟨e, a, b, c, d, f, g, i, j⟩ => .inr ⟨e, a, i ▸ ns, g ▸ pk, b ▸ f ▸ log, pre, post, (j _).2 at', d ▸ o1, c ▸ o2⟩
  have lt := (List.getElem?_eq_some_iff.1 at').1
  obtain ⟨⟨v, _⟩, G⟩ := w
  obtain ⟨⟨⟨v', L⟩, _⟩, lg⟩ := t
  obtain ⟨e, rfl, rfl⟩ := like
  dsimp only at *
  have len : v'.onces.length = v.onces.length := by rw [o1, o2]; cases Y.O.keygen 87 o <;> simp
  have same : v'.onces.map (·.1) = v.onces.map (·.1) := by rw [o1, o2]; cases Y.O.keygen 87 o <;> simp
  cases x <;> try exact (hx trivial).elim
  · rw [signer_plain (x := .life _) (t := (((v', L), none), lg)) rfl (if_neg lt.ne')]
    simp only [onto, watch, drawn, Functor.map_map, len]
    refine Sim.both _ fun y => .inr ⟨rfl, ⟨?_, rfl, rfl⟩, ns, (update_of_ne lt.ne ..).trans pk, log, pre, post ++ (Y.O.keygen 87 y.1).toList,
      (List.getElem?_append_left lt).trans at', by simp [Vault.born, o1], by simp [Vault.born, o2]⟩
    have (d : Bytes → Prop) : (∃ e ∈ v'.onces, d e.1) = ∃ e ∈ v.onces, d e.1 := by
      have (K : List (Bytes × Bytes)) : (∃ e ∈ K, d e.1) = ∃ x ∈ K.map (·.1), d x := by simp
      rw [this, this, same]
    rw [e]; simp only [Vault.born, this fun k => ∃ e' ∈ Y.O.keygen 87 y.1, keyDig Y.O k = keyDig Y.O e'.1]
  · rename_i k m
    have tk : v'.onces.take pre.length = pre := by rw [o2, List.append_assoc, List.take_left]
    by_cases c : (Y.O.keygen 87 o).map (·.1) = some k ∧ k ∉ pre.map (·.1)
    · obtain ⟨kk, hk, rfl⟩ := Option.map_eq_some_iff.1 c.1
      have fd : v.onces.find? (·.1 = kk.1) = some kk := by
        rw [o1, hk, List.append_assoc, List.find?_append, List.find?_eq_none.2 fun e he d => c.2 (List.mem_map.2 ⟨e, he, of_decide_eq_true d⟩)]; simp
      have yes : (Y.O.keygen 87 o).map (·.1) = some kk.1 ∧ ∃ n, L[h]? = some (.inl n) ∧ kk.1 ∉ (v'.onces.take n).map (·.1) := ⟨c.1, _, at', tk.symm ▸ c.2⟩
      simp only [signer, beside, Option.isSome_none, Bool.false_eq_true, if_false, sealing, if_pos yes]
      simp only [serve_map, serve_call, sgn, Functor.map_map, onto, watch, drawn, vault, fd, hk, Option.map_some, Option.bind_some]
      refine Sim.both _ fun r => .inr ⟨rfl, ⟨by rw [e], rfl, rfl⟩, ns, pk, fun m' σ d => ?_, pre, post, at', o1, o2⟩
      rcases List.mem_cons.1 d with d | d
      · cases Prod.mk.inj d |>.1
        exact ⟨_, c.1, by rw [← (Prod.mk.inj d).2]; exact List.mem_cons_self⟩
      · exact (log m' σ d).imp fun _ c => ⟨c.1, List.mem_append_right _ c.2⟩
    · rw [signer_plain (x := .«seal» k m) (t := (((v', L), none), lg)) rfl (if_neg fun ⟨a, n, b, d⟩ => c ⟨a, by cases at'.symm.trans b; exact tk ▸ d⟩)]
      have fd : v'.onces.find? (·.1 = k) = v.onces.find? (·.1 = k) := by
        simp only [o1, o2, List.append_assoc, List.find?_append]
        cases f : pre.find? (·.1 = k) with
        | some _ => rfl
        | none =>
          cases hk : Y.O.keygen 87 o with
          | none => rfl
          | some kk =>
            have : kk.1 ≠ k := fun d => c ⟨by rw [hk, ← d]; rfl, fun b => let ⟨e, he, b⟩ := List.mem_map.1 b; List.find?_eq_none.1 f e he (decide_eq_true b)⟩
            simp [this]
      simp only [onto, watch, drawn, vault, Functor.map_map, fd]
      exact Sim.both _ fun r => .inr ⟨rfl, ⟨by rw [e], rfl, rfl⟩, ns, pk, fun m' σ d => (log m' σ d).imp fun _ c => ⟨c.1, List.mem_append_right _ c.2⟩, pre, post, at', o1, o2⟩
  · rename_i k m σ
    have es : v'.sealed = v.sealed := by rw [e]
    simp only [signer, beside, Option.isSome_none, Bool.false_eq_true, if_false, sealing, serve_pure, map_pure, onto, watch, drawn, vault, es]
    refine Sim.pure ?_
    split
    · rename_i c
      exact .inl ⟨_, rfl, ⟨k, c.2.1, c.2.2.1⟩, fun d => let ⟨p, a, b⟩ := log m σ d; c.2.2.2 (by cases c.2.1.symm.trans a; exact b)⟩
    · rename_i c
      exact .inr ⟨trivial, ⟨e, rfl, rfl⟩, fun d => d.elim ns fun d => c ⟨⟨_, at'⟩, pk.symm.trans d.1, d.2⟩, pk, log, pre, post, at', o1, o2⟩
variable (E B) in
theorem seal_le (h : ℕ) : seen E B ideal (·.2.sealed h) ≤ .ofReal ((onceScheme Y.O).suf E (toSeal B h)) := by
  have top : mean (unif Key) (fun o => mean E.start fun e => ends E.answer B (signer h o) (((.start, []), none), []) e (Forged o)) ≤ .ofReal ((onceScheme Y.O).suf E (toSeal B h)) := by
    have e (sk) : (onceScheme (R := R) Y.O).oracle sk = sgn (Y := Y) sk := funext₂ fun x _ => by cases x <;> rfl
    unfold SigScheme.suf
    simp only [e]
    change _ ≤ ENNReal.ofReal (E.Pr (sample (unif Key) >>= fun o => Prog.serve (sgn (Y := Y) ((Y.O.keygen 87 o).map (·.2))) ((fun r => r.2.2.getD ([], [])) <$> B.serve (beside
      (R' := fun _ : Bytes => Option Bytes) fun x u => if u.2.isSome then (fun r => (r.1, r.2, u.2)) <$> drawn ideal x u.1 else sealing h ((Y.O.keygen 87 o).map (·.1)) x u)
      ((.start, []), none)) [] >>= fun r => pure ((∃ k ∈ (Y.O.keygen 87 o).map (·.1), Y.O.verify 87 k r.1.1 r.1.2 = true) ∧ (r.1.1, some r.1.2) ∉ r.2)))
    simp only [Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind, Env.mean_law, serve_map, serve_serve_pair,
      mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure, pure_bind, ends]
    refine mean_mono _ fun o _ => mean_mono _ fun e _ => mean_mono _ fun r _ => ind_mono fun ⟨f, hf, c⟩ => ?_
    rw [Option.mem_def.1 hf]; exact c
  refine le_trans ?_ top
  rw [mean_comm]
  refine mean_mono _ fun e _ => ends_early (Pre := Before h) (Post := Since h) (Won := Forged) forged_stays (fun _ _ => id) since_step (fun _ _ _ c d => (c.2.1 d).elim) ?_
    (fun _ _ c d => (c.2.2.2.2.1 d).elim) B ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, id, fun _ => by simp⟩ e
  rintro x w t ⟨like, o1, log, pk, ns, no⟩
  rcases x with z | x
  · exact .inl ⟨(·, t) <$> call z, fun _ => by simp only [signer, beside, serve_map, serve_call, sgn, Functor.map_map], Sim.both _ fun _ => ⟨rfl, like, o1, log, pk, ns, no⟩⟩
  by_cases hx : match x with | .life _ | .«seal» .. | .sealed .. => False | _ => True
  · exact .inl ⟨_, fun o => (others hx like o).1, (others (h := h) hx like 0).2.mono fun r r' ⟨e, a, b, c, d, f, g, i, j⟩ =>
      ⟨e, a, c.trans (o1.trans d.symm), b.trans log, g ▸ pk, i ▸ ns, fun n c => no n ((j n).1 c)⟩⟩
  obtain ⟨⟨v, _⟩, G⟩ := w
  obtain ⟨⟨⟨v', L⟩, _⟩, lg⟩ := t
  obtain ⟨e, rfl, rfl⟩ := like
  dsimp only at *
  subst log
  rw [o1] at e
  generalize v'.forged = f at e
  subst e
  cases x <;> try exact (hx trivial).elim
  · by_cases c : L.length = h
    · subst c
      refine .inr ?_
      simp only [signer, beside, Option.isSome_none, Bool.false_eq_true, if_false, sealing, if_true, serve_pure, map_pure, onto, watch, drawn, ideal, Functor.map_map]
      refine fun _ g e F F' _ hF => ?_
      simp only [one_mul, add_zero, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_sample_seq, mean_lawWith_pure, mean_unif_prod, mean_const]
      refine mean_mono _ fun o _ => hF _ _ ⟨.inr ⟨rfl, ⟨?_, rfl, rfl⟩, ns, update_self .., nofun, v.onces, [], by simp, by simp [Vault.born], ?_⟩, rfl⟩
      all_goals cases Y.O.keygen 87 o <;> simp [Vault.born]
    · refine .inl ⟨_, fun o => signer_plain rfl (if_neg c), ?_⟩
      simp only [onto, watch, drawn, Functor.map_map]
      refine Sim.both _ fun y => ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, (update_of_ne (Ne.symm c) ..).trans pk, ns, fun n d => ?_⟩
      rw [List.getElem?_append] at d
      split at d
      · exact no n d
      · have := (List.getElem?_eq_some_iff.1 d).1
        simp at this; omega
  · refine .inl ⟨_, fun o => signer_plain rfl (if_neg fun ⟨_, n, c, _⟩ => no n c), ?_⟩
    simp only [onto, watch, drawn, vault, Functor.map_map]
    exact Sim.both _ fun y => ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, pk, ns, no⟩
  · refine .inl ⟨pure ((), (({ v with forged := f }, L), none), []), fun o => ?_, Sim.pure ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, pk, fun d => Or.elim d ns fun d => (by cases pk.symm.trans d.1), no⟩⟩
    simp only [signer, beside, Option.isSome_none, Bool.false_eq_true, if_false, sealing, serve_pure, map_pure, if_neg fun c : (∃ n, L[h]? = some (Sum.inl n)) ∧ _ => c.1.elim no]

end Refine.Freshet.Whole.Links
