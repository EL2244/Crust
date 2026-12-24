import Refine.NilasRoot.Proof.Game.Moves
import Refine.NilasRoot.Proof.Approver
/-! # A win on the code breaks the composition -/
noncomputable section
namespace Refine.NilasRoot.Code
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Classical
open Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (Root Vouched Fields sharedH certContext accepted Certified Forged)

theorem formatted_inj {c m m' : Bytes} (h : Nilas.formatted c m = Nilas.formatted c m') : m = m' := by
  simpa [Nilas.formatted] using h
theorem free_le {x : Bytes} {τ e} (h : termsOf x = some (τ, e)) : τ.free.length ≤ 255 := by
  unfold termsOf at h
  split at h <;> cases h
  have := (x.getD 16 0).isLt
  simp only [List.length_take]; omega
theorem head_eq {c : Bytes} {T : ℕ} (h : 1 + T ≤ c.length) (h0 : (c.getD 0 0).val = T) :
    c.take (1 + T) = Nilas.le 1 ((((c.drop 1).take T).map Fin.val).length) ++ (((c.drop 1).take T).map Fin.val).map (Fin.ofNat 256) := by
  obtain _ | ⟨x, c⟩ := c
  · simp at h
  have l : T ≤ c.length := by simp at h; omega
  have e : x.val = T := h0
  have : (List.take T c).map (Fin.ofNat 256 ∘ Fin.val) = List.take T c :=
    (List.map_congr_left fun y _ => Fin.ext (Nat.mod_eq_of_lt y.isLt)).trans (List.map_id _)
  simp only [Nat.add_comm 1, List.take_succ_cons, List.drop_one, List.tail_cons, List.map_map, List.length_map,
    List.length_take, Nat.min_eq_left l, this]
  exact congrArg (· :: _) (Fin.ext (by simp [← e, Fin.ofNat, Nat.mod_eq_of_lt x.isLt]))

variable {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} {n : ℕ} {C : Calls Y}
  (F : Face Y root) (W : Tester C.toOutside) (t : Tables Y Z₀) (a : Rho × Mat) (ps : List Party)
theorem moves_eq {l : List (Pass root)} {l' : List (_root_.NilasRoot.Pass (join F n))}
    (h : List.Forall₂ (Passed F W t a) l l') : l'.map (·.move) = l.map (·.move) := by
  induction h with
  | nil => rfl
  | cons r _ ih => exact congrArg₂ List.cons r.1 ih

theorem proper {u : Pass root} {u' : _root_.NilasRoot.Pass (join F n)} (h : Passed F W t a u u') : u.Proper := by
  obtain ⟨-, -, v, hv, -, ⟨sh, e⟩, al, y, hy, ey⟩ := h
  obtain ⟨c1, c2, -, -, -, c6, τ, hτ, c7⟩ := certOf_some W a hv
  refine ⟨c2 ▸ c1 ▸ sh.1.2.2.1, by rw [← c2, ← c1]; exact ⟨sh.1.2.2.2.1, sh.1.2.2.2.2.1⟩, τ, hτ, c7 ▸ al, y, hy,
    hashOf W t (bytes u.list.val) v.L, ?_⟩
  rcases ey with ey | ⟨-, an, sr, M, hM, ey⟩
  · exact .inl (by rw [ey, e, ← c6, ← c7]; rfl)
  · refine .inr ?_
    rw [ey]
    refine (_root_.NilasRoot.X509.readMessage_formatted M).trans ((_root_.NilasRoot.X509.reads _ _ _ _ _ M hM).trans ?_)
    rw [e, ← c6, ← c7, List.take_of_length_le (by simp)]; rfl
/-- The calls whose matrix is set at the seed of a key read that key from its encoding. -/
theorem keyOf_encode (k : PK) : keyOf (C.mat (k.rho, k.A)) k.encode = k := by
  obtain ⟨e1, e2⟩ := PK.encode_inj (encode_keyOf (C.mat (k.rho, k.A)) (PK.length_encode k)
    (Vector.replicate 6 (Vector.replicate 5 (Vector.replicate 256 0))))
  have e3 : (keyOf (C.mat (k.rho, k.A)) k.encode).A = k.A := (congrArg (C.mat (k.rho, k.A)) e1).trans (C.own (k.rho, k.A))
  obtain ⟨r, A, t⟩ := k
  exact congr (congrArg₂ PK.mk e1 e3) e2

theorem view_parts {f f' : Fields} (h : _root_.NilasRoot.X509.view f = _root_.NilasRoot.X509.view f') :
    List.ofFn f.h = List.ofFn f'.h ∧ keyBytes f = keyBytes f' ∧ f.terms = f'.terms := by
  obtain ⟨e1, e2, e3⟩ := _root_.NilasRoot.X509.View.mk.inj h
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at e1
  exact ⟨e1, e2, e3⟩

/-- The end of the composition's game, for either format. -/
theorem ends (good : Good C t.nilas a ps) (o : Output F.Aux) {s u d} {m : Nilas.State Y.P Y.I}
    (h1 : Code.Rel (C.O t.nilas a) ps s.leaf u m) (h4 : List.Forall₂ (Passed (n := n) F W t a) s.passes d.passes)
    {c₀ M₀ σ pk : Bytes} (free : ¬ Free F.both (Nilas.formatted c₀ M₀)) (guard : F.guarded t o.aux (Nilas.formatted c₀ M₀) s.held)
    (hv : (C.O t.nilas ((F.pk t o.aux s.held).rho, (F.pk t o.aux s.held).A)).verify 0 (F.pk t o.aux s.held).encode
      (Nilas.formatted c₀ M₀) σ = true) (nodup : (o.sigs.map (·.val)).Nodup) {now : ℕ} {ctx : Bytes}
    (same : o.sigs ≠ [] → ctx = bytes o.ctx.val)
    (pass : ∀ f, Forms F.both f (Nilas.formatted c₀ M₀) → f.terms.notBefore ≤ now ∧ now ≤ f.terms.notAfter ∧
      ctx.length ≤ 255 ∧ fix 32 pk = fix 32 (keyBytes f) ∧ ∀ σ ∈ o.sigs, (C.O t.nilas a).verify 0 (keyBytes f)
        (Nilas.formatted (bytes o.ctx.val) (bytes o.M.val)) (bytes σ.val) = true)
    (w : Uncertified F o s (Nilas.formatted c₀ M₀) σ ∨ ∃ h rest, Unapproved F o s (Nilas.formatted c₀ M₀) h rest ∧
      ∀ f, Forms F.both f (Nilas.formatted c₀ M₀) → h = List.ofFn f.h ∧ rest = keyBytes f ++ f.terms.bytes) :
    let x : _root_.NilasRoot.Output (join F n) := ⟨F.key o.aux, Nilas.formatted c₀ M₀, F.wit o.aux (Nilas.formatted c₀ M₀) (sigOf σ),
      C.mat a (fix 32 pk), now, ctx, bytes o.M.val, o.sigs.map fun σ => sigOf (bytes σ.val)⟩
    Common.fixed (t.model F n) (accepted (fun o' s => ¬ Certified o' s ∨ Forged (((certOf W a o.list o.cert).map (marked a)).getD
      ⟨⟨0, 0, 0, []⟩, [], 0, 0, ⟨0, 0, []⟩, []⟩) o' s) x (d, s.held, (a, keysOf ps), m)) = PMF.pure True := by
  intro x
  have valid : Common.fixed t (ofRoot (root.valid x.key x.m x.w s.held)) = PMF.pure True := by
    have := (C.stock t.nilas _ _ c₀ M₀ σ (PK.length_encode _) hv).2.2
    rw [keyOf_encode] at this
    rw [F.valid, this, PMF.pure_map]
    exact congrArg _ (eq_true ⟨trivial, guard⟩)
  obtain ⟨v, read, ver⟩ : ∃ v, (join F n).read x.m = some v ∧ Common.fixed (t.model F n)
      (_root_.NilasRoot.onLeaf ((join F n).verify v x.signed ((a, keysOf ps), m))) = PMF.pure True := by
    by_cases formed : ∃ f, Forms F.both f x.m
    swap; · exact ⟨none, (if_neg free).trans (congrArg some (if_neg formed)), rfl⟩
    obtain ⟨f, hf⟩ := formed
    obtain ⟨d1, d2, dctx, epk, hpass⟩ := pass f hf
    have lpk : (keyBytes f).length = 1952 := PK.length_encode _
    have key : f.key a x.signed = keyOf (C.mat a) (keyBytes f) := by
      obtain ⟨e1, e2⟩ := PK.encode_inj (encode_keyOf (C.mat a) lpk (Vector.replicate 6 (Vector.replicate 5
        (Vector.replicate 256 0)))).symm
      exact read_pk C a _ (⟨[], f.rho, C.mat a (fix 32 pk), f.t1, f.terms, []⟩ : Nilas.Certificate Unit) e1
        (congrArg (C.mat a) epk) e2
    refine ⟨_, read_formed n F hf, ?_⟩
    rw [verify_view]
    refine ((fixed_onLeaf t _).trans (fixed_signed t.nilas a f x.signed)).trans (congrArg _ (eq_true
      ⟨d1, d2, dctx, ?_, ?_⟩))
    · have e : x.signed.sigs = (o.sigs.map (·.val)).map (fun l => sigOf (bytes l)) := by rw [List.map_map]; rfl
      rw [e]
      refine nodup.map_on fun x hx y hy e => ?_
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hx
      obtain ⟨σ', hσ', rfl⟩ := List.mem_map.1 hy
      have s1 := C.stock t.nilas a _ _ _ (bytes σ.val) lpk (hpass σ hσ)
      have s2 := C.stock t.nilas a _ _ _ (bytes σ'.val) lpk (hpass σ' hσ')
      exact bytes_inj.1 (sigOf_inj s1.1 s2.1 s1.2.1 s2.2.1 e)
    · rw [all_map, key]
      intro y hy
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hy
      obtain rfl := same (List.ne_nil_of_mem hσ)
      exact (pure_inj ((C.stock t.nilas a _ _ _ (bytes σ.val) lpk (hpass σ hσ)).2.2.symm.trans
        (Nilas.Split.fixed_accepts (P := Y.P) (I := Y.I) t.nilas ..))) ▸ trivial
  rw [accepted, read, Option.elim_some]
  refine (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_onRoot t _).trans ((fixed_ofRoot t _).symm.trans valid))).trans
    ((PMF.pure_bind ..).trans ((fixed_bind ..).trans ((congrArg (PMF.bind · _) ver).trans ((PMF.pure_bind ..).trans
      (fixed_ret _ ⟨trivial, trivial, ?_⟩))))))
  rcases w with w | ⟨h, rest, ⟨fits, q, hq, ql, qc, named, j, hj, p, y, hy, hp, hL, count⟩, parts⟩
  · exact .inl fun cert => w (by rw [← moves_eq F W t a h4]; exact cert)
  obtain rfl := same (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt count))
  obtain ⟨u', hu', e1, -, v, hv, e2, -, -, z, hz, e4⟩ := forall₂_mem_left h4 hq
  replace e2 := e2 (ql ▸ fits)
  rw [ql, qc] at hv
  obtain rfl : (F.key o.aux, Nilas.formatted c₀ M₀) = z := Option.some.inj (named.symm.trans hz)
  obtain ⟨rfl, rfl⟩ := parts _ e4
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := certOf_some W a hv
  rw [fits.2.2] at c2 c3 c4
  rw [hv]
  refine .inr ⟨u', hu', e2, (congrArg root.names e1).trans named, ?_⟩
  have hL' : v.L.key j.val = Option.some y.key := c1 ▸ hL
  refine ⟨j.val, by show _ ∈ v.S; rw [c2]; exact List.mem_map_of_mem hj, p, (y.key, y.kept), ?_, h1.corrupt ▸ hp, hL',
    fun z hz hk => ?_, ?_⟩
  · show m.keys[p]? = _
    rw [h1.keys, keysOf_get, ← h1.parties, hy]; rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
    have apart : fix 32 y.key ≠ a.1 := by
      have len := keys_length fits.1.1 y.key (by
        unfold Nilas.Committee.key at hL; split at hL; · cases hL
        exact List.mem_of_getElem? hL)
      obtain ⟨sd, la, _ | id⟩ := y
      · exact absurd len (by split <;> simp [Party.key])
      · exact (good _ (h1.parties ▸ List.mem_of_getElem? hy) id rfl).2.1
    simp only [Option.map_some, Option.getD_some, marked, List.getElem_zip, List.getElem_map] at hk ⊢
    rw [if_neg fun ⟨k', hk', e⟩ => apart (Option.some.inj (Eq.trans hk'.symm hk) ▸ e)]
    exact c5 _ (List.getElem_mem _)
  · show m.approvals p _ _ < (o.sigs.map _).length
    rw [List.length_map]
    refine lt_of_le_of_lt ?_ count
    have eb : List.ofFn u'.fields.h ++ (bytes o.cert.val).take (1 + Y.T) ++ (keyBytes u'.fields ++ u'.fields.terms.bytes) =
        (⟨u'.fields.h, v.S, u'.fields.key a x.signed, u'.fields.terms⟩ : Nilas.Vouch).bytes := by
      rw [head_eq c3 c4, ← c2]
      simp only [Nilas.Vouch.bytes, List.append_assoc]; rfl
    rw [h1.log, eb]
    unfold Nilas.State.approvals
    rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
    exact List.countP_mono_left fun e _ he => by
      rw [beq_iff_eq] at he; subst he; exact beq_self_eq_true _

/-- Terms whose dates fit 64 bits have one encoding. -/
theorem terms_inj {τ τ' : Nilas.Terms} (h₁ : τ.notBefore ≤ τ.notAfter) (h₂ : τ.notAfter < 2 ^ 64) (h₃ : τ'.notBefore < 2 ^ 64)
    (h₄ : τ'.notAfter < 2 ^ 64) (e : τ.bytes = τ'.bytes) : τ = τ' := by
  have len (k n : ℕ) : (Nilas.le k n).length = k := List.length_ofFn
  simp only [Nilas.Terms.bytes, List.append_assoc] at e
  obtain ⟨e₁, e⟩ := List.append_inj e (by rw [len, len])
  obtain ⟨e₂, e⟩ := List.append_inj e (by rw [len, len])
  obtain ⟨-, e₃⟩ := List.append_inj e (by rw [len, len])
  obtain ⟨a, b, c⟩ := τ
  obtain ⟨a', b', c'⟩ := τ'
  obtain rfl : a = a' := _root_.NilasRoot.le_inj (k := 8) (h₁.trans_lt h₂) h₃ e₁
  obtain rfl : b = b' := _root_.NilasRoot.le_inj (k := 8) h₂ h₄ e₂
  exact congrArg _ e₃
/-- No string under the context of certificates is free. -/
theorem not_free {both : Prop} (M : Bytes) : ¬ Free both (Nilas.formatted certContext M) := by
  rintro ((⟨c, M', l, -, n, e⟩ | e) | ⟨-, c⟩ | ⟨M', v, e, -⟩)
  · exact n (_root_.NilasRoot.X509.same_context l (by decide) e.symm)
  · revert e; simp [Nilas.formatted]
  · have := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 c).2).1
    revert this; decide
  · exact absurd (_root_.NilasRoot.X509.same_context (by decide) (by decide) e) (by decide)
theorem wins_carry (H : Claim) (good : Good C t.nilas a ps) (o : Output F.Aux) (T s u) (m : (join F n).game.σ)
    (h : Related F W t a ps T s u m) (w : wins F C.toOutside t a o s) : let x := o.read (n := n) F W (C.mat a) a
    Common.fixed (t.model F n) (accepted (fun o' s => ¬ Certified o' s ∨ Forged x.2 o' s) x.1 m) = PMF.pure True := by
  obtain ⟨d, ρ, ak, m⟩ := m
  obtain ⟨⟨u, -, h1, -⟩, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h2 h3
  let _ : nilas.Ext := C.X (C.O t.nilas a)
  have hX := (C.runs t.nilas a).1
  rcases w with hb | ⟨u, hu, bad⟩ | w
  · exact absurd hb (by rw [h1.sound]; decide)
  · obtain ⟨u', -, h⟩ := forall₂_mem_left h4 hu
    exact absurd (proper F W t a h) bad
  unfold Output.read
  rcases hx : o.x509 with _ | ⟨x, σ⟩ <;> simp only [hx] at w
  swap
  · obtain ⟨b, nu, guard, hv, nodup, pass, w⟩ := w
    have read : ∀ f, Forms F.both f (Nilas.formatted [] x) → _root_.NilasRoot.X509.read x = some (_root_.NilasRoot.X509.view f) :=
      fun f hf => by
        rw [← (forms_read hf).2, ← _root_.NilasRoot.X509.readMessage_formatted]
        rw [_root_.NilasRoot.X509.readForm, dif_neg]
        · rfl
        rintro ⟨_, e⟩
        exact absurd (_root_.NilasRoot.X509.same_context (by decide) (by decide) e) (by decide)
    simp only [reduceCtorEq, false_and, if_false]
    refine ends F W t a ps good o h1 h4 (fun c => ?_) guard hv nodup (fun _ => rfl) (fun f hf => ?_) (w.imp id fun ⟨v, hv, w⟩ =>
      ⟨_, _, w, fun f hf => ?_⟩)
    · rcases c with (⟨c, M, l, ne, -, e⟩ | e) | c | c
      exacts [ne (_root_.NilasRoot.X509.same_context l (by decide) e.symm), by simp [Nilas.formatted] at e, c.1 b, nu c]
    · obtain ⟨p1, p2, p3, p4⟩ := pass ⟨f, hf⟩ _ (read f hf)
      exact ⟨p1, p2, (bytes_length _).trans_le p3, by simp only [Option.elim, read f hf]; rfl, p4⟩
    · obtain rfl := Option.some.inj (Eq.trans hv.symm (read f hf))
      exact ⟨List.take_of_length_le (by simp), rfl⟩
  obtain ⟨hsh, pub, epub, w⟩ := w
  have big := usize_big
  set K := F.pk t o.aux s.held
  obtain ⟨hstr, -, hchk⟩ := (H.2 (C.O t.nilas (K.rho, K.A))).2.1
  obtain ⟨rc, ec, hc⟩ := WP.spec_imp_exists (hchk { toExt := C.X (C.O t.nilas (K.rho, K.A)) } .MlDsa65 pub o.cred
    (C.runs t.nilas _).1 (by unfold Short at hsh; omega))
  simp only [verdict, value_ok ec, Option.bind_some] at w
  set c := bytes o.cred.val with hc'
  rcases hτ : termsOf (c.drop 2016) with _ | ⟨τ, e⟩ <;> simp only [hτ] at hc
  · subst hc; exact w.elim
  split_ifs at hc with own hv
  · subst hc; exact w.elim
  swap; · subst hc; exact w.elim
  obtain ⟨k, rfl, -, k1, k2, k3, k4⟩ := hc
  obtain ⟨bs, ebs, hbs⟩ := mapM_value o.sigs (fun σ => certificate.Certified.verify k o.now o.ctx o.M σ) _
    (fun σ _ => WP.spec_imp_exists (verifiesSignature _ _ k o.now o.ctx o.M σ hX))
  obtain ⟨st, est, hst⟩ := WP.spec_imp_exists (hstr k (by
    have l1 := congrArg List.length k2
    have l2 := congrArg (fun τ => τ.free.length) k3
    have := free_le hτ
    simp only [terms, bytes_length, List.length_take] at l1 l2
    omega))
  simp only [ebs, Option.bind_some, value_ok est, Option.map_some] at w
  by_cases hall : bs.all id = true
  swap; · rw [if_neg hall] at w; exact w.elim
  rw [if_pos hall] at w
  obtain ⟨nodup, w⟩ := w
  have hpass : ∀ σ ∈ o.sigs, ((k.terms.not_before.val ≤ o.now.val ∧ o.now.val ≤ k.terms.not_after.val) ∧
      o.ctx.val.length ≤ 255 ∧ (C.O t.nilas a).verify 0 (bytes k.pk.val)
        (Nilas.formatted (bytes o.ctx.val) (bytes o.M.val)) (bytes σ.val) = true) := fun σ hσ => by
    obtain ⟨b, hb, hr⟩ := forall₂_mem_left hbs hσ
    exact hr.1 (by simpa using List.all_eq_true.1 hall b hb)
  obtain ⟨room, eτ, ee⟩ : termsEnd c 2016 ≤ c.length ∧ τ = termsAt c 2016 ∧ e = termsEnd c 2016 - 2016 := by
    have := NilasRoot.termsOf_drop c 2016
    rw [hτ] at this
    split at this <;> cases this
    exact ⟨by omega, rfl, rfl⟩
  have low : 2016 + 17 ≤ termsEnd c 2016 := Nat.le_add_right _ _
  have eu : bytes st.val = c.take (2016 + e) := by
    rw [hst, k1, k2, k3, eτ, termsAt_bytes c 2016 room, ← ee, show 2016 + e = 64 + (1952 + e) by omega, List.take_add,
      List.take_add, List.drop_drop, List.append_assoc]
  have le : (c.take (2016 + e)).length = 2016 + e := by rw [List.length_take]; omega
  rw [eu, le] at w
  rcases w with w | ⟨some, w⟩ | ⟨guard, w⟩
  · exact absurd (List.take_prefix ..) w
  · obtain ⟨σ0, hσ0⟩ := List.exists_mem_of_ne_nil _ some
    exact absurd ⟨_, hτ, by rw [← k3]; exact (hpass σ0 hσ0).1⟩ w
  have plain : ∀ f, Forms F.both f (Nilas.formatted certContext (c.take (2016 + e))) → f.bytes = c.take (2016 + e) := by
    rintro f (h | ⟨-, _, _, _, -, h⟩)
    · exact (formatted_inj h).symm
    · exact absurd (_root_.NilasRoot.X509.same_context (by decide) (by decide) h) (by decide)
  have parts : ∀ f : Fields, f.bytes = c.take (2016 + e) →
      List.ofFn f.h = c.take 64 ∧ keyBytes f = bytes k.pk.val ∧ f.terms = τ := fun f h => by
    rw [← eu, hst, Fields.bytes, List.append_assoc, List.append_assoc] at h
    have l1 : (bytes k.list.val).length = 64 := by rw [k1, List.length_take]; omega
    have l2 : (bytes k.pk.val).length = 1952 := by rw [k2, List.length_take, List.length_drop]; omega
    obtain ⟨a1, a2⟩ := List.append_inj h (by rw [l1]; simp)
    obtain ⟨a2, a3⟩ := List.append_inj a2 (by rw [l2]; exact PK.length_encode _)
    refine ⟨a1.trans k1, a2, ?_⟩
    rw [← k3]
    exact terms_inj f.fit.1 f.fit.2.1 k.terms.not_before.hBounds k.terms.not_after.hBounds a3
  simp only [Option.elim, hτ, Option.map_some, Option.getD_some, true_and]
  refine ends F W t a ps good o h1 h4 (not_free _) guard (by rw [← epub]; exact C.wider _ _ _ _ _ hv) nodup (fun h => by rw [if_neg h])
    (fun f hf => ?_) (w.imp id fun w => ⟨_, _, w, fun f hf => ?_⟩)
  · obtain ⟨-, e2, e3⟩ := parts f (plain f hf)
    have key : fix 32 (c.drop 64) = fix 32 (keyBytes f) := funext fun i => by
      have := i.isLt
      simp only [e2, k2, fix, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (show i.val < 1952 by omega)]
    split_ifs with none
    · exact ⟨e3 ▸ le_rfl, e3 ▸ f.fit.1, Nat.zero_le _, key, fun σ hσ => by simp [none] at hσ⟩
    · obtain ⟨σ0, hσ0⟩ := List.exists_mem_of_ne_nil _ none
      obtain ⟨⟨d1, d2⟩, dctx, -⟩ := hpass σ0 hσ0
      rw [e2, e3, ← k3]
      exact ⟨d1, d2, (bytes_length _).trans_le dctx, e2 ▸ key, fun σ hσ => (hpass σ hσ).2.2⟩
  · rw [← plain f hf, Fields.bytes, List.append_assoc]
    exact ⟨List.take_left' (by simp), List.drop_left' (by simp)⟩
end Refine.NilasRoot.Code
