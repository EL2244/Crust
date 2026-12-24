import Sylvanite.Witness.PremFault
import Sylvanite.Witness.RefineReps
import Sylvanite.Proof.Impl.Bridge
/-!
The premises of `Bridge.System` and `Bridge.ModuleEnds` are met on api.rs: in each suite, under some hash function,
ops.rs validates a key, blinds under it and finalizes with outputs, and stores a server and an evaluator.
-/
open Aeneas Aeneas.Std sylvanite_core sylvanite_bridge Result ENNReal
namespace Sylvanite.Witness.BridgeRun
open Final Impl Impl.Bridge Impl.Code Answered
open Sylvanite.Comp hiding pure bind

theorem finishes {Q R Leak} (S : Scheme Q R Leak) (H : ∀ q, R q) {ok t xs} (o : ok t xs)
    (h : true ∈ ((S.honest ok fun _ _ => pure (t, xs)).eval H).support) :
    ∃ pk r l ck l' req st resp l'' ys st', (l, some ck) ∈ ((S.validate pk (some r)).eval H).support ∧
      (l', some (req, st)) ∈ ((S.blind ck t xs).eval H).support ∧
      ((l'', some ys), st') ∈ ((S.finalize st resp).eval H).support := by
  simp only [Scheme.honest, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨s, -, ⟨l, k⟩, hk, h⟩ := h
  rcases k with _ | ⟨sk, pk⟩
  · simp at h
  simp only [pure_bind, o, if_true, Scheme.checked, Scheme.session, Scheme.request, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨r, ⟨⟨l₁, q⟩, ⟨⟨l₀, ck⟩, hv, hb⟩, hr⟩, h⟩ := h
  rcases q with _ | ⟨req, st⟩
  · obtain rfl : r = _ := by simpa using hr
    simp at h
  rcases ck with _ | ck
  · simp at hb
  simp only [eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨l₂, p⟩, -, hr⟩ := hr
  rcases p with _ | resp
  · obtain rfl : r = _ := by simpa using hr
    simp at h
  simp only [eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨⟨l₃, out⟩, st'⟩, hf, hr⟩ := hr
  obtain rfl : r = _ := by simpa using hr
  rcases out with _ | ys
  · simp at h
  obtain ⟨⟨l', _⟩, hb, ⟨⟩⟩ : ∃ o ∈ ((S.blind ck t xs).eval H).support, o.2 = some (req, st) := by
    simp only [eval_map, PMF.mem_support_map_iff] at hb
    exact hb.imp fun _ e => ⟨e.1, congrArg Prod.snd e.2⟩
  exact ⟨pk, _, l₀, ck, l', req, st, resp, l₃, ys, st', hv, hb, hf⟩

theorem value_some {α} {x : Result α} {a} (h : value x = some a) : x = ok a := by
  unfold value at h
  cases x <;> simp at h
  rw [h]

theorem length_vecs {l v} (h : vecs l = some v) : v.length = l.length := by
  have (l : List Final.Bytes) : ∀ v, l.mapM vec = some v → v.length = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [Option.bind_eq_some_iff]; exact fun v _ _ w e c => c ▸ congrArg (· + 1) (ih w e)
  obtain ⟨w, e, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> cases h
  simpa using this l w e

/-- The calls of api.rs in an honest run. -/
theorem api_run (s : SuiteId) : ∃ O, letI := Hashing.oracle O
    ∃ pk ref key xs info rnd req st resp ys st', api.PublicKey.validate s.row.rust.id pk ref = ok (.Ok key) ∧
      api.PublicKey.blind key xs info rnd = ok (.Ok (req, st)) ∧ xs.length < 2 ^ 31 ∧
      api.PublicKey.finalize key st resp = ok (.Ok ys, st') := by
  have al : s.row.Allowed [] (List.replicate s.row.P.nMain []) := ⟨by simp, fun _ => rfl, by simp, by simp⟩
  obtain ⟨O, h⟩ := below (lt_of_le_of_lt ((Claim.live s).2.1 false Hashing.oracle
    (fun _ _ => pure ([], List.replicate s.row.P.nMain [])) 0 (2 ^ 42) (fun _ _ => .pure ..) le_rfl) (small s))
  refine ⟨O, ?_⟩
  let _ := Hashing.oracle O
  obtain ⟨pk, r, l, ck, l', req, st, resp, l'', ys, st', hv, hb, hf⟩ := finishes _ O al (by
    rw [PMF.mem_support_iff]
    intro z
    have := PMF.tsum_coe ((Scheme.honest (s.row.api false (Hashing.oracle O)) s.row.Allowed
      fun _ _ => pure ([], List.replicate s.row.P.nMain [])).eval O)
    rw [tsum_fintype, Fintype.sum_bool, z, zero_add] at this
    exact h.ne this)
  set c := apiCalls s.row.rust.id false
  replace hv : (l, some ck) = plain (on₂ (fun pk r => c.validate pk (some r)) pk r) := (PMF.mem_support_pure_iff ..).1 hv
  obtain ⟨rnd, hb⟩ : ∃ rnd, (l', some (req, st)) = c.blindOn ck [] (List.replicate s.row.P.nMain []) rnd := by
    replace hb : _ ∈ PMF.support _ := eval_map (H := O) .. ▸ (show _ ∈ (Comp.eval O (c.blindOn ck [] _ <$> Comp.coin _)).support from hb)
    exact ((PMF.mem_support_map_iff ..).1 hb).imp fun _ e => e.2.symm
  replace hf := (PMF.mem_support_pure_iff ..).1 hf
  unfold on₂ at hv
  cases h₁ : slice pk <;> cases h₂ : slice r <;> rw [h₁, h₂] at hv
  iterate 3 cases hv
  obtain ⟨ref, -, ev⟩ := of_andThen (f := api.PublicKey.validate _ _) (shown_some (f := fun _ => true) (x := c.validate _ (some _)) hv)
  unfold Calls.blindOn at hb
  split at hb; swap; · cases hb
  rename_i t xs rnd' _ hx _
  have eb := shown_some hb
  dsimp only [c, withDigest] at eb
  split at eb; swap; · cases ok_injective eb
  obtain ⟨⟨req', s₀⟩, rb, e⟩ := of_andThen eb
  cases ok_injective e
  split at hf; swap; · cases hf
  rename_i resp' _
  cases ef : value (c.finalize (ck, s₀) resp') <;> rw [ef] at hf
  · cases hf
  obtain ⟨⟨o, s₁⟩, rf, e⟩ := of_bind (value_some ef)
  cases ok_injective e
  cases o with
  | Err _ => simp [Code.plain, shown, value] at hf; cases hf
  | Ok y =>
    refine ⟨_, ref, ck, xs, t, _, req', s₀, resp', y, s₁, ev, rb, ?_, rf⟩
    rw [length_vecs hx, List.length_replicate]
    cases s <;> decide

variable {S K St Sk E R X : Type} {I : scheme.Scheme S K St Sk E} {J : error.Rand R}

theorem exists_args (l : List (List U8)) (h : l.length < 2 ^ 32) (h' : ∀ x ∈ l, x.length ≤ Usize.max) : ∃ a : Args, Are a l :=
  ⟨.from (l.attach.map fun x => ⟨.from x.1 (h' _ x.2)⟩) (by simp; scalar_tac), by simp [Are, Function.comp_def, alloc.vec.Vec.val]⟩

/-- A new table is not full, and storing one object in it leaves it not full. -/
theorem first {T} {t : handles.Table T} (e : handles.Table.new T = ok t) (x : T) :
    ¬ Full t ∧ ∀ o t', ops.store t x = ok (o, t') → ¬ Full t' := by
  cases ok_injective e
  refine ⟨by simp [Full], fun o t' h => ?_⟩
  have : ops.store ⟨0#u64, .new _, .new _⟩ x ⦃ p => ¬ Full p.2 ⦄ := by
    unfold ops.store handles.Table.add handles.SLOTS handles.SERIALS
    dsimp only
    step with first_free_spec as ⟨s, s1, s2, s3⟩
    have s0 : s.val = 0 := by simpa [alloc.vec.Vec.deref] using s1
    step as ⟨i, hi⟩
    have i0 : i.val = 0 := by rw [← s0]; scalar_tac
    split; · scalar_tac
    split; · scalar_tac
    step as ⟨a, ha⟩
    step as ⟨i2, hi2⟩
    step as ⟨h, hh⟩
    step as ⟨n, hn⟩
    rw [if_pos (UScalar.eq_of_val_eq (by simp [s0]))]
    step as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    step with bytes_spec as ⟨b, hb⟩
    simp [Full, hv1, hn]
  exact of_ok (p := fun p => ¬ Full p.2) this h

theorem validate_stores {t t' : Tab K St Sk E X} {input label pk ref c k o} (p : Are input [label.val, pk.val, ref.val])
    (n : Names label c) (hr : I.validate c pk ref = ok (.Ok k)) (h : ops.validate I t input = ok (o, t')) :
    ∃ o, ops.store t (.Key k) = ok (o, t') := by
  have n2 : scheme.code_of label = _ := n
  unfold ops.validate at h
  rcases ex3 input with ⟨-, c⟩ | ⟨x, y, z, e, ha, q⟩
  · exact (c _ _ _ p).elim
  obtain ⟨e0, e1, e2, -⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [List.cons.injEq] using q.unique p
  simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl),
    idx (a := input) (i := 1#usize) (by rw [ha]; rfl), idx (a := input) (i := 2#usize) (by rw [ha]; rfl),
    deref_eq e0, deref_eq e1, deref_eq e2, n2, hr] at h
  obtain ⟨⟨o, u⟩, e, h⟩ := of_bind h
  refine ⟨o, e.trans ?_⟩
  cases o with
  | Err _ => cases ok_injective h; rfl
  | Ok _ => obtain ⟨_, -, h⟩ := of_bind h; cases ok_injective h; rfl

/-- Validate, Blind and Finalize through the table, for schemes and a generator under which the three calls succeed. -/
theorem through {label : Bridge.Str} {c pk ref key xs info rng rng' req st resp ys st'} (n : Names label c)
    (v : I.validate c pk ref = ok (.Ok key)) (b : scheme.blind_with I J key xs info rng = ok (.Ok (req, st), rng'))
    (l : xs.length < 2 ^ 31) (f : I.finalize key st resp = ok (.Ok ys, st')) :
    ∃ (t t' t'' : Tab K St Sk E X) (k h : U64) (input : Args) (o : Reply), Reached I J t ∧ look t k = some (.Key key) ∧
      look t h = none ∧ Call I J (t, rng) (t', rng') ∧ look t' h = some (.State k st) ∧
      Are input [le 8 h.val, resp.val] ∧ ops.finalize I t' input = ok (o, t'') ∧ Emits (ys.val.map (·.val)) o := by
  obtain ⟨t₀, e₀, w₀, -⟩ := WP.spec_imp_exists (handles_ok (ops.Object K St Sk E X)).new
  obtain ⟨a₁, p₁⟩ := exists_args [label.val, pk.val, ref.val] (by simp) (by simp [Slice.property])
  obtain ⟨⟨o₁, t⟩, e₁, s₁⟩ := WP.spec_imp_exists ((clientOps I J X).validate t₀ a₁ label pk ref c _ w₀ p₁ n v)
  obtain ⟨k, ad, -⟩ := s₁.resolve_right fun s => (first e₀ (.Key key)).1 s.2.2
  obtain ⟨_, es⟩ := validate_stores p₁ n v e₁
  have lk : look t k = some (.Key key) := by simp [ad.look]
  obtain ⟨a₂, p₂⟩ := exists_args (le 8 k.val :: info.val :: xs.val.map (·.val)) (by simp; scalar_tac)
    (by simp [Slice.property]; scalar_tac)
  obtain ⟨⟨o₂, t', r⟩, e₂, rfl, s₂⟩ := WP.spec_imp_exists ((clientOps I J X).blind t rng a₂ info k xs key _ _ ad.wf p₂ lk b)
  obtain ⟨h, ad', -⟩ := s₂.resolve_right fun s => (first e₀ _).2 _ _ es s.2.2
  have nw : look t h = none := Option.eq_none_iff_forall_ne_some.2 fun x e => ad'.new.1 (look_old ad.wf e)
  have ne : k ≠ h := by rintro rfl; rw [nw] at lk; cases lk
  obtain ⟨a₃, p₃⟩ := exists_args [le 8 h.val, resp.val] (by simp) (by simp [Slice.property]; scalar_tac)
  obtain ⟨⟨o₃, t''⟩, e₃, -, s₃⟩ := WP.spec_imp_exists ((clientOps I J X).finalize t' a₃ resp h k st key _ _ ad'.wf p₃
    (by simp [ad'.look]) (by simp [ad'.look, ne, lk]) f)
  exact ⟨t, t', t'', k, h, a₃, o₃, ⟨t₀, rng, rng, e₀, .single (.validate _ _ _ _ _ e₁)⟩, lk, nw, .blind _ _ _ _ _ _ e₂,
    by simp [ad'.look], p₃, e₃, s₃⟩

theorem named (s : SuiteId) : ∃ label, Names label s.row.rust.id := by
  have kn : Scheme.Known s.row.rust.id.val := by cases s <;> (unfold Scheme.Known; decide +kernel)
  obtain ⟨label, -, hl⟩ := WP.spec_imp_exists (Scheme.naming.label _ kn)
  obtain ⟨o, n, ho⟩ := WP.spec_imp_exists (Scheme.naming.codeOf label.deref)
  obtain rfl : o = some s.row.rust.id := (ho _).2 ⟨kn, by
    have : ∀ x ∈ Scheme.nameOf s.row.rust.id.val, x < 97 := by cases s <;> decide +kernel
    rw [deref_val, ← hl] at *
    exact List.map_congr_left fun x hx => if_neg fun c => (this _ (List.mem_map_of_mem hx)).not_ge c.1⟩
  exact ⟨_, n⟩

/-- A generator that counts its draws and returns `c`. -/
def counting (c : Buf) : error.Rand ℕ := ⟨fun r _ => ok (some c, r + 1)⟩

/-- A key of the suite is stored, Blind under it adds a state with one draw, and Finalize on that state returns outputs. -/
theorem session (s : SuiteId) (X : Type) : ∃ O, letI := Hashing.oracle O
    ∃ c, let J := counting c; (∀ r n, Ends (J.draw r n)) ∧
    ∃ (t t' t'' : Tab _ _ _ _ X) (k h : U64) (key : _) (st : _) (input : Args) (resp : _) (out : _),
      Api.IsKey s.row.rust.id key ∧ Reached Scheme.plain J t ∧ look t k = some (.Key key) ∧ look t h = none ∧
      Call Scheme.plain J (t, 0) (t', 1) ∧ look t' h = some (.State k st) ∧
      Are input [le 8 h.val, resp] ∧ ops.finalize Scheme.plain t' input = ok (.Ok out, t'') := by
  obtain ⟨O, pk, ref, key, xs, info, rnd, req, st, resp, ys, st', v, b, l, f⟩ := api_run s
  refine ⟨O, ?_⟩
  let _ := Hashing.oracle O
  obtain ⟨label, n⟩ := named s
  refine ⟨⟨rnd.to_slice⟩, fun _ _ => ⟨_, rfl⟩, ?_⟩
  obtain ⟨t, t', t'', k, h, a, o, h₁, h₂, h₃, h₄, h₅, h₆, h₇, out, rfl, -⟩ :=
    through (I := Scheme.plain) (J := counting ⟨rnd.to_slice⟩) (X := X) (rng := 0) (rng' := 1) (info := info) (req := req) (st := st) n
      ((Scheme.plain_ok.validate _ pk ref.to_slice ref (by simp)).trans v)
      (by rw [(fresh _ _).blind, Scheme.plain_ok.coins.1]
          simp only [drawn, counting, bind_ok]
          exact (congrArg (Std.bind · _) ((Scheme.plain_ok.blind key xs info _ rnd (by simp [deref_val, alloc.vec.Vec.val])).trans b)).trans (bind_ok ..))
      l (by rw [Scheme.plain_ok.finalize]; exact f)
  exact ⟨t, t', t'', k, h, key, st, a, _, out, .inr (.inl ⟨_, _, v⟩), h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

/-- A server and an evaluator of the suite are stored. -/
theorem servers (s : SuiteId) (X : Type) {R} (J : error.Rand R) (r : R) : ∃ O, letI := Hashing.oracle O
    ∃ (t t' : Tab _ _ _ _ X) (h h' : U64) (srv : _) (ev : _), Api.IsSrv s.row.rust.id srv ∧
      (∃ ek, api.Evaluator.load s.row.rust.id ek = ok (.Ok ev)) ∧ Reached Scheme.plain J t ∧ look t h = some (.Secret srv) ∧
      Reached Scheme.plain J t' ∧ look t' h' = some (.Eval ev) := by
  obtain ⟨O, ⟨seed, srv, pk, -, -, -, g, -⟩, -⟩ := PremFault.honest s
  refine ⟨O, ?_⟩
  let _ := Hashing.oracle O
  obtain ⟨-, -, -, ⟨-, -, A, -⟩, -⟩ := (Claim.correct s).1 O
  obtain ⟨ref, _, _, _, sk, ek, ev, er, -, -, -, -, -, -, -, -, -, el, ee, ev', -⟩ := A srv pk ⟨_, .inl g⟩
  obtain ⟨label, n⟩ := named s
  obtain ⟨t₀, e₀, w₀, -⟩ := WP.spec_imp_exists (handles_ok (ops.Object api.PublicKey api.Session api.Server api.Evaluator X)).new
  obtain ⟨a, p⟩ := exists_args [label.val, sk.deref.val] (by simp) (by simp [Slice.property])
  obtain ⟨a', p'⟩ := exists_args [label.val, ek.deref.val] (by simp) (by simp [Slice.property])
  obtain ⟨v, ev, -⟩ := WP.spec_imp_exists (Scheme.plain_ok.secretRef srv ref er)
  obtain ⟨⟨o, t⟩, e, _, _, -, -, st⟩ := WP.spec_imp_exists ((serverOps Scheme.plain J X).server t₀ a label _ _ _ w₀ p n el
    fun _ c => by cases c; exact ⟨v, ek, ev, ee⟩)
  obtain ⟨⟨o', t'⟩, e', st'⟩ := WP.spec_imp_exists ((serverOps Scheme.plain J X).evaluator t₀ a' label _ _ _ w₀ p' n ev')
  obtain ⟨h, ad, -⟩ := st.resolve_right fun s => (first e₀ (.Secret srv)).1 s.2.2
  obtain ⟨h', ad', -⟩ := st'.resolve_right fun s => (first e₀ (.Secret srv)).1 s.2.2
  exact ⟨t, t', h, h', srv, _, ⟨_, .inr ⟨pk, _, .inl g⟩, .inl rfl⟩, ⟨_, ev'⟩, ⟨t₀, r, r, e₀, .single (.server _ _ _ _ _ e)⟩, by simp [ad.look],
    ⟨t₀, r, r, e₀, .single (.evaluator _ _ _ _ _ e')⟩, (ad'.look h').trans (if_pos rfl)⟩

end Sylvanite.Witness.BridgeRun
