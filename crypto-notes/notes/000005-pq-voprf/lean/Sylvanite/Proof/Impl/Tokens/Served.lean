import Sylvanite.Spec.Tokens.Served
import Sylvanite.Proof.Impl.Tokens.Serve
import Sylvanite.Proof.Impl.Tokens.EngineShape
import Sylvanite.Proof.Impl.Tokens.ForgeOwn
/-! The servers on serve.rs play the forging game. -/
open Aeneas Aeneas.Std sylvanite_tokens ENNReal
namespace Sylvanite.Impl.Tok.Served
open Final hiding Bytes
open Final.Model Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Served Impl.Tok.Engine
open Sylvanite.Comp hiding pure

variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {code : U8}
  {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {M : Model Q R} {H : ∀ q, R q} (ρ : Runs I code S H)
  (h : Holding S Sk E)

/-- Each reference belongs to a key that is held. -/
def Held (s : Ledger) (t : S.Servers) : Prop :=
  s.refs.length = t.keys.length ∧ ∀ (j : ℕ) r, s.refs[j]? = some (some r) → ∃ x pk, t.keys[j]? = some (some (x, pk)) ∧
    ρ.sk (h.secret x) x ∧ ∃ e, h.eval x = some e ∧ ρ.ev e x

variable {ρ h} {k : Kind} {s : Ledger} {t : S.Servers}

theorem Held.owned (a : Held ρ h s t) {e j} (o : s.owner k e = some j) : ∃ x pk, t.keys[j]? = some (some (x, pk)) ∧
    mine k s t e = some (j, x) ∧ ρ.sk (h.secret x) x ∧ ∃ e, h.eval x = some e ∧ ρ.ev e x := by
  have := o
  unfold Ledger.owner at this
  split at this
  swap; · cases this
  obtain ⟨l, e', -⟩ := List.idxOf?_eq_some_iff.1 this
  obtain ⟨x, pk, b, c⟩ := a.2 j _ ((List.getElem?_eq_getElem l).trans (congrArg some e'))
  exact ⟨x, pk, b, by simp [mine, o, b], c⟩

theorem each_get {α} {keys hl} {f : ℕ → directory.Entry → α} (i : ℕ) :
    (each keys hl f).val[i]? = keys[i]?.map (f i) := by simp [each]

theorem toAnswer_parts (a) : toAnswer (Served.parts a).2 (Served.parts a).1 = a := by
  cases a <;> simp [Served.parts, toAnswer, toVec_bytes]

theorem draw_lift (hM : M.Fixed H) (a : Held ρ h s t) (keys : Slice directory.Entry) (other : ℕ → Sk) (f : ℕ → Option Bytes × Bool)
    (u) (l : List (message.Request × Option Usize)) (b : Book)
    (hf : ∀ n r (i : Option Usize), l.reverse[n]? = some (r, i) →
      match (i.bind (keys.val[·.val]?)).bind (s.owner k) with
      | some _ => (f n).2 = false
      | none => item I (each keys.val keys.property fun i e => (mine k s t e).elim (other i) (h.secret ·.2)) (r, i) =
          .ok (toAnswer (f n).2 (f n).1)) :
    Lift (fun x o => o.2 = u ∧ o.1.2 = t ∧ o.1.1.2.2 = { s with book := x } ∧
        List.Forall₂ (fun x a => item I (each keys.val keys.property fun i e => (mine k s t e).elim (other i) (h.secret ·.2))
          x = .ok a) l o.1.1.2.1) 0
      (PMF.pure (noteAll I h k keys.val s t l b))
      ((serve S.servers (answers S k keys (fun n => (f n).1) (fun n => (f n).2) l { s with book := b }) t).run M.step u) := by
  generalize hs : (each keys.val keys.property fun i e => (mine k s t e).elim (other i) (h.secret ·.2)) = secrets at hf ⊢
  induction l generalizing b with
  | nil => exact Lift.pure ⟨rfl, rfl, rfl, .nil⟩
  | cons x l ih =>
    obtain ⟨r, i⟩ := x
    have h0 := hf l.length r i (by simp)
    have next : ∀ b lk y, item I secrets (r, i) = .ok (toAnswer (f l.length).2 y) → Lift
        (fun x o => o.2 = u ∧ o.1.2 = t ∧ o.1.1.2.2 = { s with book := x } ∧
          List.Forall₂ (fun x a => item I secrets x = .ok a) ((r, i) :: l) o.1.1.2.1) 0
        (PMF.pure (noteAll I h k keys.val s t l b))
        (((serve S.servers (answers S k keys (fun n => (f n).1) (fun n => (f n).2) l { s with book := b }) t).run
          M.step u).map fun o =>
          (((lk ++ o.1.1.1, toAnswer (f l.length).2 y :: o.1.1.2.1, o.1.1.2.2), o.1.2), o.2)) := fun b lk y e => by
      rw [← PMF.map_id (PMF.pure _)]
      exact Lift.map_iff ((ih b fun n r i hn => hf n r i (by
        rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1, hn])).mono
        (fun _ _ x => ⟨x.1, x.2.1, x.2.2.1, .cons e x.2.2.2⟩) le_rfl)
    have ow : Ledger.owner { s with book := b } k = s.owner k := rfl
    simp only [noteAll, answers, ow]
    rcases e : (i.bind (keys.val[·.val]?)).bind (s.owner k) with _ | j <;> rw [e] at h0 <;> dsimp only at h0 ⊢
    · have : (i.bind fun i => keys.val[i.val]?).bind (mine k s t) = none := by
        rcases x : i.bind (keys.val[·.val]?) with _ | en
        · rfl
        · rw [x, Option.bind_some] at e; simp [mine, e]
      simp only [this, serve_bind, run_bind, pure_def, serve_pure, run_pure, PMF.pure_bind, bind_pure_map]
      exact next b [] _ h0
    · obtain ⟨en, he, hj⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨x, pk, hk, mn, rel, -⟩ := a.owned hj
      obtain ⟨y, hy, n1, cp⟩ := ρ.answer _ x r.blinded.deref r.extensions.deref rel
      rw [bv_deref, bv_deref] at cp
      simp only [he, Option.bind_some, mn, serve_bind, run_bind, bind_pure_map, Tok.ask, Scheme.noted, serve_map, serve_call,
        Scheme.servers, Scheme.onKey, hk, run_map, hM.hon, eval_map, PMF.map_comp, PMF.bind_map, Function.comp_def, pure_def,
        serve_pure, run_pure, hy, val_ok]
      refine Lift.bind_right fun o ho => ?_
      obtain ⟨i, rfl, he'⟩ := Option.bind_eq_some_iff.1 he
      have hx : secrets.val[i.val]? = some (h.secret x) := by rw [← hs, each_get, he']; simp [mn]
      rw [cp o ho]
      refine next (S.note b (.eval j (bytesV r.extensions.val) (bytesV r.blinded.val)) ([o.1], o.2)) [o.1] o.2 ?_
      simp only [h0, item, hx, serve.evaluate, hy, bind_tc_ok, toAnswer, ← cp o ho]
      rcases y with y | y
      · simp [okOf, toVec_bytes]
      · cases y <;> first | rfl | exact (n1 rfl).elim

theorem servers_keys (q) (nk : ∀ src, q ≠ .key src) : ∀ o ∈ ((S.servers q t).eval H).support, o.2.keys = t.keys := by
  have on : ∀ {β} i (d : β) c, ∀ o ∈ ((S.onKey t i d c).eval H).support, o.2 = t := fun i d c o ho => by
    unfold Scheme.onKey at ho
    split at ho
    · rw [eval_map] at ho; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; rfl
  intro o ho
  cases q
  case key src => exact (nk src rfl).elim
  case start =>
    simp only [Scheme.servers, eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    exact (congrArg Servers.keys (on _ _ _ x hx) :)
  case finish =>
    simp only [Scheme.servers] at ho
    split at ho
    · rw [eval_map] at ho; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; rfl
  all_goals
    simp only [Scheme.servers] at ho
    exact congrArg _ (on _ _ _ o ho)

theorem held_key (a : Held ρ h s t) (g : h.Runs ρ) (src b) : ∀ o ∈ ((S.servers (.key src) t).eval H).support,
    Held ρ h { s with book := b, refs := s.refs ++ [o.1.2.map Prod.snd] } o.2 := by
  have sd : ∀ o ∈ ((S.newSeed src t).eval H).support, o.2.keys = t.keys := fun o ho => by
    rcases src with _ | ⟨j, l⟩ <;> simp only [Scheme.newSeed] at ho
    · rw [eval_map] at ho; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; rfl
    · split at ho
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; rfl
      · simp only [eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho
        obtain ⟨_, -, _, -, rfl⟩ := ho; rfl
  have add : ∀ (x : Option (S.SK × Bytes)) (t' : S.Servers), t'.keys = t.keys ++ [x] →
      (∀ y ∈ x, ρ.sk (h.secret y.1) y.1 ∧ ∃ e, h.eval y.1 = some e ∧ ρ.ev e y.1) →
      Held ρ h { s with book := b, refs := s.refs ++ [x.map fun y => S.ref y.1] } t' := fun x t' e p => by
    refine ⟨by simp [e, a.1], fun j r hj => ?_⟩
    rw [e]
    by_cases lt : j < s.refs.length
    · rw [List.getElem?_append_left lt] at hj
      rw [List.getElem?_append_left (a.1 ▸ lt)]; exact a.2 j r hj
    · have := (List.getElem?_eq_some_iff.1 hj).1
      obtain rfl : j = s.refs.length := by simp at this; omega
      rcases x with _ | y
      · simp at hj
      · exact ⟨y.1, y.2, by simp [a.1], p y rfl⟩
  intro o ho
  simp only [Scheme.servers, eval_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨⟨_ | sd', t'⟩, hx, ho⟩ := ho
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    exact add none _ (congrArg (· ++ _) (sd _ hx)) (by simp)
  · simp only [eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho
    obtain ⟨⟨l, x⟩, hy, rfl⟩ := ho
    have := add x { t' with keys := t'.keys ++ [x] } (congrArg (· ++ _) (sd _ hx)) (by rintro y ⟨⟩; exact g _ _ _ _ hy)
    simpa [Function.comp_def] using this

variable {𝒪 : List Byte → Block} [Hashing 𝒪]

theorem admit_eq (o : origin.Origin) (keys : Slice E) (field now) : val (serve.admit I o keys field now) =
    (claim o field now).bind fun
      | .Err e => some (.Err e)
      | .Ok c => keys.val[c.key.val]?.elim (some (.Err .Forged)) fun x =>
        (val (I.verify x c.input.deref c.info.deref c.auth.to_slice)).map (if · then .Ok c else .Err .Forged) := by
  unfold claim serve.admit
  rw [val_bind]
  rcases val (auth.read_credential field) with _ | c | e
  · rfl
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Engine.val_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  simp only [Option.bind_some, core.result.Result.Insts.CoreOpsTry.branch, val_bind, Engine.val_ok]
  rcases val (origin.check o c now) with _ | c | e
  · rfl
  swap
  · simp [Engine.val_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  simp only [Option.bind_some, Engine.val_ok]
  by_cases l : c.key.val < keys.length
  · rw [if_pos (by scalar_tac), List.getElem?_eq_getElem l]
    have ix : Slice.index_usize keys c.key = .ok keys.val[c.key.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem l]
    simp only [ix, bind_tc_ok, lift, val_bind, Option.elim]
    rcases val (I.verify ..) with _ | _ | _ <;> simp [Engine.val_ok]
  · rw [if_neg (by scalar_tac), List.getElem?_eq_none (by simpa using l), Engine.val_ok]; rfl

abbrev Rel (ρ : Runs I code S H) (h : Holding S Sk E) (a : Ledger × S.Servers)
    (b : List (Option Bytes) × Ledger × S.Servers) : Prop := b = (a.1.refs, a) ∧ Held ρ h a.1 a.2

theorem query (hM : M.Fixed H) (g : h.Runs ρ) {F : Foreign Sk E} (hF : F.True I) (k home) (q : SQ Sk E) (a b u)
    (r : Rel ρ h a b) :
    Lift (fun o o' => o.1.1 = o'.1.1 ∧ Rel ρ h o.1.2 o'.1.2 ∧ o.2 = o'.2) 0
      ((hon (servers I h k F home q a) : M.Prog (q.Ans Leak × _)).run M.step u)
      ((through (relay k F) (through (tokenServers S k home) fun q s => hon (S.servers q s)) q b).run M.step u) := by
  obtain ⟨s, t⟩ := a
  obtain ⟨rfl, hd⟩ := r
  rw [hM.hon]
  rcases q with q | ⟨keys, al, form, body, now, other, grant⟩ | ⟨o, field, now, fs, other⟩ | ⟨i, how⟩
  · cases q
    case eval =>
      simp only [servers, relay, through, tokenServers, drive_map, drive_call, pure_def, drive_pure, map_pure, run_map,
        run_pure, eval_pure, PMF.pure_map]
      exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
    all_goals
      simp only [servers, relay, through, tokenServers, Tok.ask, Scheme.noted, drive_map, drive_call, run_map, hM.hon,
        eval_map, PMF.map_comp]
      refine Lift.of_map _ _ _ fun x hx => ⟨rfl, ⟨rfl, ?_⟩, rfl⟩
    case key => exact held_key hd g _ _ x hx
    all_goals
      have e := servers_keys _ (by simp) x hx
      exact ⟨hd.1.trans (congrArg _ e.symm), fun j r y => e ▸ hd.2 j r y⟩
  · simp only [servers, relay, through]
    split
    · simp only [pure_def, drive_pure, map_pure, run_map, run_pure, eval_pure, PMF.pure_map]
      exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
    rename_i us
    replace us := not_not.1 us
    simp only [drive_map, drive_call, through, tokenServers]
    split
    · simp only [pure_def, drive_pure, map_pure, run_map, run_pure, eval_pure, PMF.pure_map]
      exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
    obtain ⟨ok, b1, b2⟩ := val_of_spec (keys_ok_spec keys)
    obtain ⟨p | x, p1, p2⟩ := val_of_spec (plan_spec keys al form body now (short_of_ok (b2.1 (by simp_all)).1)) <;>
      simp only [planned, p1] at us ⊢
    swap
    · simp only [pure_def, drive_pure, map_pure, run_map, run_pure, eval_pure, PMF.pure_map]
      exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
    split
    · simp only [pure_def, drive_pure, map_pure, run_map, run_pure, eval_pure, PMF.pure_map]
      exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
    have len : p.keys.length = p.requests.length := by simpa [keysV] using p2.keyed.length_eq.symm
    let s' : Ledger := { s with charged := s.charged + p.charge.val, allowed := al.val.map (bytesV ·.val) ++ s.allowed }
    have := draw_lift (s := s') (k := k) hM hd keys other
      (foreign k F s.refs keys.val other (p.requests.val.zip p.keys.val)) u (p.requests.val.zip p.keys.val) s.book
      fun n r i hn => by
        have ow : ∀ e, s'.owner k e = Ledger.owner { refs := s.refs } k e := fun _ => rfl
        simp only [foreign, hn]
        rcases i with _ | i
        · rfl
        simp only [Option.bind_some]
        rcases e : keys.val[i.val]? with _ | en
        · simp [item, each_get, e, toAnswer]
        simp only [Option.bind_some, ow]
        rcases e' : Ledger.owner { refs := s.refs } k en with _ | j
        · have m : mine k s' t en = none := by simp [mine, ow, e']
          simp only [item, each_get, e, Option.map_some, m, Option.elim, Option.isSome_none, Bool.false_eq_true, if_false,
            toAnswer_parts]
          exact hF.answer _ _ (us i en e ⟨_, List.mem_reverse.1 (List.mem_of_getElem? hn), rfl⟩ e')
        · rfl
    simp only [drive_bind, run_bind, run_map, pure_def, eval_pure, PMF.pure_map, PMF.map_bind, ← serve_eq_drive]
    refine (PMF.pure_bind (noteAll I h k keys.val s' t (p.requests.val.zip p.keys.val) s.book) fun _ => PMF.pure _) ▸ Lift.bind0 this ?_
    rintro bk hb
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb
    rintro ⟨⟨⟨lk, an, s₁⟩, t₁⟩, u₁⟩ ⟨e₁, e₂, e₃, fa⟩
    dsimp only at e₁ e₂ e₃ fa
    subst s₁ t₁ u₁
    have e := answer_eq _ p an len fa
    erw [e]
    rcases (toSlice an).bind fun an => val (issuer.reply p an) with _ | ⟨st, bd⟩ <;>
      simp only [pure_def, serve_pure, run_pure, PMF.pure_map] <;> refine Lift.pure ?_ <;> exact ⟨rfl, ⟨rfl, hd⟩, rfl⟩
  · simp only [servers, relay, through, eval_pure, pure_def, PMF.pure_map]
    split
    · simp only [pure_def, drive_pure, map_pure, run_map, run_pure, PMF.pure_map]
      exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
    rename_i us
    replace us := not_not.1 us
    simp only [drive_map, drive_call, through, tokenServers]
    split
    · simp only [pure_def, drive_pure, map_pure, run_map, run_pure, PMF.pure_map]
      exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
    obtain ⟨ok, b1, b2⟩ := val_of_spec (origin_ok_spec o)
    obtain ⟨c | x, c1, c2⟩ := claim_spec o field now (b2.1 (by simp_all)) <;>
      simp only [admit_eq, checked, c1, Option.bind_some]
    swap
    · simp only [pure_def, drive_pure, map_pure, run_map, run_pure, PMF.pure_map]
      exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
    obtain ⟨tk, -, -, -, -, -, en', he', nm, -⟩ := c2 c rfl
    obtain ⟨en, he, rfl⟩ : ∃ en, o.keys.val[c.key.val]? = some en ∧ entryV en = en' := by
      simpa [originV, entriesV] using he'
    simp only [each_get, he, Option.map_some, Option.elim, Option.bind_some, drive_bind, run_bind, run_map, PMF.map_comp,
      PMF.map_bind]
    rcases e : s.owner k en with _ | j
    · have m : mine k s t en = none := by simp [mine, e]
      have hv := hF.verdict o field now other c c1 (us _ en he ⟨en, he, UScalar.eq_of_val_eq nm.1⟩ e)
      simp only [m, Option.bind_none, Option.getD_none, hv, Engine.val_ok, Option.map_some, verdict, pure_def, drive_pure,
        run_pure, PMF.pure_bind]
      cases F.verdict o field now other
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, pure_def, drive_pure, run_pure, PMF.pure_map]
        exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
      simp only [Bool.not_true, Bool.false_eq_true, if_true, if_false, spend, he]
      rcases Store.insert .. with _ | ⟨_ | _, _⟩ <;> simp only [pure_def, drive_pure, run_pure, PMF.pure_map] <;>
        exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
    · obtain ⟨x, pk, hk, mn, -, ev, e1, rel⟩ := hd.owned e
      obtain ⟨v, hv, a⟩ := ρ.verify _ _ c.input.deref c.info.deref c.auth.to_slice rel
      simp only [mn, Option.bind_some, e1, Option.getD_some, hv, Engine.val_ok, Option.map_some, verdict, Tok.ask, Scheme.noted,
        drive_map, drive_call, Scheme.servers, Scheme.onKey, hk, run_map, hM.hon, eval_map, PMF.map_comp, PMF.bind_map]
      refine Lift.bind_right fun y hy => ?_
      obtain rfl := a y (by simpa [bv_deref, bv] using hy)
      simp only [Function.comp_apply]
      cases y.2
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, pure_def, drive_pure, run_pure, PMF.pure_map]
        exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
      simp only [Bool.not_true, Bool.false_eq_true, if_true, if_false, spend, he]
      rcases Store.insert .. with _ | ⟨_ | _, _⟩ <;> simp only [pure_def, drive_pure, run_pure, PMF.pure_map] <;>
        exact Lift.pure ⟨rfl, ⟨rfl, hd⟩, rfl⟩
  · simp only [servers, relay, through, tokenServers, drive_map, drive_call, pure_def, drive_pure, map_pure, run_map,
      run_pure, eval_pure, PMF.pure_map]
    refine Lift.pure ?_
    rcases (s.stores i).restart how with _ | st <;> exact ⟨trivial, ⟨rfl, hd⟩, rfl⟩

theorem joined (hM : M.Fixed H) : Joined I h code H M := by
  rintro ⟨ρ, g⟩ F hF k home A
  simp only [Served.ledger, Tok.ledger, relayed, Scheme.real, serve_eq_drive, drive_map, wrap_map, drive_wrap, run_map',
    PMF.map_comp]
  exact Lift.eq_of (run_lift_of (Ψ := fun o o' => Rel ρ h o.2 o'.2) fun u =>
    (drive_lift (Rel ρ h) (query hM g hF k home) A (s := ({}, {})) (s' := ([], {}, {})) ⟨rfl, rfl, by simp⟩ u).mono
      (fun _ _ x => x.2.1) le_rfl) fun _ _ x => by simp [x.1]

theorem tables_true : (Foreign.tables : Foreign (Sk ⊕ Table) (E ⊕ Bool)).True (withTables I) where
  answer x r hx := by
    rcases x with x | f
    · cases hx
    simp only [serve.evaluate, withTables, Sum.elim_inr, bind_tc_ok, Foreign.tables]
    rcases f .. with v | e
    · rfl
    · cases e <;> rfl
  verdict o field now other c e hx := by
    obtain ⟨cr, e1, e⟩ := Option.bind_eq_some_iff.1 e
    rcases cr with cr | cr
    swap; · cases e
    have : Shape.Post (origin.check o cr now) fun r => ∀ c, r = .Ok c → origin.first_named o cr.token.key_id now = .ok c.key := by
      unfold origin.check
      repeat' first | (refine .ok ?_; rintro _ ⟨⟩; done) | (refine .ok ?_; rintro _ ⟨⟩; assumption) |
        refine .bind fun _ _ => ?_ | split | dsimp only
    have k := this _ (val_some.1 e) c rfl
    rcases ho : other c.key.val with x | v
    · rw [ho] at hx; cases hx
    · simp [Foreign.tables, withTables, e1, k, Engine.val_ok, ho]

/-- The runs of `ρ`, taken on the left keys of `withTables I`. -/
def runsLeft (ρ : Runs I code S H) : Runs (withTables I) code S H :=
  { ρ with
    sk := fun x b => ∃ y, x = .inl y ∧ ρ.sk y b
    ev := fun x b => ∃ y, x = .inl y ∧ ρ.ev y b
    answer := by rintro _ b req info ⟨y, rfl, r⟩; exact ρ.answer y b req info r
    verify := by rintro _ b x info z ⟨y, rfl, r⟩; exact ρ.verify y b x info z r }

omit [Hashing 𝒪] in
theorem left_runs (g : h.Runs ρ) : h.left.Runs (runsLeft ρ) := fun s l x pk m =>
  let ⟨a, e, b, c⟩ := g s l x pk m
  ⟨⟨_, rfl, a⟩, .inl e, congrArg (Option.map _) b, e, rfl, c⟩

omit [Hashing 𝒪] in
theorem cost_relay (u : M.E ⊕ Q → ℕ) {w : FQ → ℕ} {v : SQ Sk E → ℕ}
    (h1 : ∀ q, w (.srv q) ≤ v (.srv q)) (h2 : ∀ a b c d e f j x y, w (.issue a b c d e x y j) ≤ v (.issue a b c d e f j))
    (h3 : ∀ a b c d e x, w (.redeem a b c d x) ≤ v (.redeem a b c d e)) (h4 : ∀ a b, w (.restart a b) ≤ v (.restart a b))
    (F : Foreign Sk E) (q s) : (relay (M := M) (Leak := Leak) k F q s).Cost (Sum.elim u w) (v q) := by
  have c : ∀ q : FQ, (call (M := M) (RG := FQ.Ans Leak) q).Cost (Sum.elim u w) (w q) := fun q =>
    Cost.ask (w := Sum.elim u w) (.inr q)
  rcases q with q | _ | _ | _
  · cases q <;> exact .map ((c _).mono (h1 _)) _
  · simp only [relay]; split
    exacts [.pure _ _, .map ((c _).mono (h2 ..)) _]
  · simp only [relay]; split
    exacts [.pure _ _, .map ((c _).mono (h3 ..)) _]
  · exact .map ((c _).mono (h4 ..)) _

omit [Hashing 𝒪] in
/-- No hash query is added. -/
theorem relayed_hashes (F : Foreign Sk E) {A : M.Adv (SQ Sk E) (SQ.Ans Leak) Unit} {n} (a : Hashes A n) :
    Hashes (relayed k F A) n :=
  (cost_wrap (w' := fun _ => 0) (cost_relay _ (v := fun _ => 0) (by simp) (by simp) (by simp) (by simp) F) a []).map _

omit [Hashing 𝒪] in
/-- Each query causes at most one of the same kind, for weights that do not depend on the adversary's answers. -/
theorem relayed_calls (F : Foreign Sk E) {w : FQ → ℕ}
    (h2 : ∀ a b c d e x y x' y' j, w (.issue a b c d e x y j) = w (.issue a b c d e x' y' j))
    (h3 : ∀ a b c d x x', w (.redeem a b c d x) = w (.redeem a b c d x'))
    {A : M.Adv (SQ Sk E) (SQ.Ans Leak) Unit} {n} (a : Calls A (w ·.shape) n) : Calls (relayed k F A) w n :=
  (cost_wrap (cost_relay _ (v := (w ·.shape)) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ _ _ => (h2 ..).le)
    (fun _ _ _ _ _ _ => (h3 ..).le) (fun _ _ => le_rfl) F) a []).map _

/-- With the oracle's own function: the game of the claims, with an adversary that for `Foreign.closed` and `tables`
does not depend on that function. -/
theorem served_named {S : Scheme Bytes (Bridge.RB Bytes Block) Leak} {M : Model Bytes (Bridge.RB Bytes Block)}
    {ρ : Runs I code S 𝒪} {h : Holding S Sk E} (hM : M.Fixed 𝒪) (g : h.Runs ρ) {F : Foreign Sk E} (hF : F.True I) (k home)
    (A : M.Adv (SQ Sk E) (SQ.Ans Leak) Unit) :
    Served.ledger I h k F home A = namedLedger S k home (naming (relayed k F A)) :=
  (joined hM ⟨ρ, g⟩ F hF k home A).trans (own_eq S hM ..)

end Sylvanite.Impl.Tok.Served
