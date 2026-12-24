import Sylvanite.Spec.Tokens.InForce
import Sylvanite.Proof.Impl.Tokens.Redeem
import Sylvanite.Proof.Impl.Tokens.Serve
import Sylvanite.Proof.Impl.Tokens.DirKeys
import Sylvanite.Proof.Impl.Tokens.DeskRealCode
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

private theorem returns {α} {x : Result α} {p} (h : WP.spec x p) : ∃ r, x = ok r := (WP.spec_imp_exists h).imp fun _ h => h.1

theorem challenges : Challenges := fun O H o now => by
  refine ⟨fun back => ?_, fun h => ?_⟩
  · obtain ⟨⟨c, t⟩, q⟩ := WP.spec_imp_exists (@challenge_at_spec O H o now back)
    exact ⟨c, t, q⟩
  obtain ⟨b, hb, wf⟩ := WP.spec_imp_exists (@origin_ok_spec O H o)
  obtain rfl : b = true := by simpa [h] using hb.symm
  obtain ⟨r, e, a⟩ := WP.spec_imp_exists (@offer_spec O H o now)
  obtain ⟨r', e', w⟩ := @offer_written O H o now (wf.1 rfl)
  refine ⟨r, e, ?_⟩
  rintro x rfl
  obtain ⟨y, q, -⟩ := w x (Result.ok_injective ((Engine.val_some.1 e').symm.trans e))
  exact ⟨a.1, y, Engine.val_some.1 q⟩

theorem in_force : InForce := fun O H o c now h => by
  obtain ⟨b, hb, wf⟩ := WP.spec_imp_exists (@origin_ok_spec O H o)
  obtain rfl : b = true := by simpa [h] using hb.symm
  obtain ⟨r, hr, a⟩ := WP.spec_imp_exists (@origin_check_spec O H o c now (wf.1 rfl))
  have al : Allowed (originV o).kind (originV o).exts (bytesV c.extensions.val) ↔
      if o.kind.tagged then c.extensions ∈ o.extensions.val else c.extensions.val = [] := by
    unfold Allowed
    rw [show (originV o).kind.tagged = o.kind.tagged from rfl]
    split
    · exact List.mem_map_of_injective (f := fun x : alloc.vec.Vec U8 => bytesV x.val) fun _ _ e => vec_eq (bytesV_inj.1 e)
    · simp [bytesV]
  refine ⟨r, hr, ?_, ?_⟩
  · rintro x rfl
    obtain ⟨⟨k₀, ex, e, he, ⟨k₁, v, k⟩, back, le, d, t⟩, own⟩ := a
    simp only [originV, entriesV, Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at he
    obtain ⟨e, he, rfl⟩ := he
    exact ⟨⟨UScalar.eq_of_val_eq k₀, al.1 ex, e, he, UScalar.eq_of_val_eq k₁, v, k, back, le, d, t⟩, own⟩
  · rintro i _ ⟨k₀, ex, e, he, k₁, v, k, u, le, d, -⟩
    rcases r with x | _
    · exact ⟨x, rfl⟩
    exact absurd ⟨congrArg UScalar.val k₀, al.2 ex, entryV e, by simp [originV, entriesV, Option.mem_def.1 he],
      ⟨congrArg UScalar.val k₁, v, k⟩, u, le, d, rfl⟩ (a i _)

private theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y} : (x >>= f) = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  rw [← Engine.val_some, Engine.val_bind, Option.bind_eq_some_iff]
  simp only [Engine.val_some]

theorem admission : Admission := by
  refine ⟨fun I _ o keys field now x => ?_, fun field t ext ht hk he e => ?_⟩
  · unfold serve.admit
    constructor
    · intro h
      obtain ⟨c | c, e, h⟩ := bind_ok.1 h
      swap
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from] at h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
      obtain ⟨y | y, e', h⟩ := bind_ok.1 h
      swap
      · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from] at h
      simp only [bind_tc_ok] at h
      split at h
      swap
      · simp at h
      have lt : y.key.val < keys.val.length := by scalar_tac
      have ix : Slice.index_usize keys y.key = .ok keys.val[y.key.val] := by
        simp [Slice.index_usize, List.getElem?_eq_getElem lt]
      simp only [ix, bind_tc_ok, lift] at h
      obtain ⟨_ | _, v, h⟩ := bind_ok.1 h
      · simp at h
      obtain rfl : y = x := by simpa using h
      exact ⟨c, e, e', _, List.getElem?_eq_getElem lt, v⟩
    · rintro ⟨c, e, e', k, hk, v⟩
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
      have ix : Slice.index_usize keys x.key = .ok keys.val[x.key.val] := by
        simp [Slice.index_usize, List.getElem?_eq_getElem lt]
      simp only [e, e', core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      rw [if_pos (by scalar_tac)]
      simp only [ix, bind_tc_ok, lift, v, if_true]
  · obtain ⟨r, a, b⟩ := WP.spec_imp_exists (read_credential_spec field)
    rw [e, readCredential_headerOf ht hk he] at b
    rcases r with y | _
    swap; · cases b
    exact ⟨y, a, by simpa [okV, credV] using b⟩

theorem listed : Listed := fun c text now => by
  obtain ⟨r, e, -⟩ := WP.spec_imp_exists (Cl.c_list c text now)
  have sat (x : U64) : (core.num.U64.saturating_add x c.window).val = min (x.val + c.window.val) (2 ^ 64 - 1) := by
    show (BitVec.ofNat 64 (min (UScalar.max .U64) (x.val + c.window.val))).toNat = _
    have : UScalar.max .U64 = U64.max := by scalar_tac
    rw [BitVec.toNat_ofNat, this, U64.max_eq]; omega
  have same {d w x} (h : directory.shipped d w = ok (.Ok x)) : x.listed = d :=
    dirV_inj (congrArg Dir.Consistent.listed (Dir.shipped_some (gives_of (shipped_spec ..) h)).1)
  have key (d) : r = .Ok d ↔ ∃ date : U64, ∃ rest : Slice U8, bytesV text.val = be 8 date.val ++ bytesV rest.val ∧
      now.val ≤ date.val + c.window.val ∧ json.read_directory rest = ok (.Ok d.listed) ∧
      directory.shipped d.listed c.window = ok (.Ok d) := by
    unfold machine.list at e
    obtain ⟨o, go, g⟩ := WP.spec_imp_exists (get64_spec text)
    rw [go, bind_tc_ok] at e
    rcases o with _ | ⟨x, u⟩
    · cases Result.ok_injective e
      refine ⟨nofun, fun ⟨_, _, q, _⟩ => ?_⟩
      have := congrArg List.length q
      simp [be, Slice.length] at this g; omega
    obtain ⟨-, -, g⟩ := g
    have s := sat x
    simp only [lift, bind_tc_ok, uncurry, UScalar.lt_equiv] at e
    constructor
    · rintro rfl
      split at e
      · cases Result.ok_injective e
      obtain ⟨y | y, q, e⟩ := bind_ok.1 e
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at e
        obtain rfl := same e
        exact ⟨x, u, g, by omega, q, e⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from] at e
    · rintro ⟨x', u', g', l, q, sh⟩
      obtain ⟨a, b⟩ := List.append_inj (g.symm.trans g') (by simp)
      obtain rfl : x = x' := UScalar.eq_of_val_eq (by
        simpa [beVal_be _ _ (show x.val < 256 ^ 8 by scalar_tac), beVal_be _ _ (show x'.val < 256 ^ 8 by scalar_tac)] using congrArg beVal a)
      obtain rfl : u = u' := Slice.ext _ _ (bytesV_inj.1 b)
      rw [if_neg (by scalar_tac), q] at e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, sh] at e
      exact (Result.ok_injective e).symm
  refine ⟨r, e, fun d => ⟨key d, fun h => ?_⟩⟩
  obtain ⟨-, -, -, -, -, sh⟩ := (key d).1 h
  exact rules (Dir.rules_of_spaced (Dir.shipped_some (gives_of (shipped_spec ..) sh)).2.2.1) fun _ => mem_entries.2

theorem tests_return : TestsReturn := by
  refine ⟨fun c => ⟨returns (Cl.config_ok_spec c), returns (Desk.roomy_spec c)⟩, fun m => returns (limit_spec m), fun keys => ?_,
    fun O H o => returns (@origin_ok_spec O H o)⟩
  obtain ⟨b, hb, h⟩ := WP.spec_imp_exists (keys_ok_spec keys)
  exact ⟨b, hb, fun t al form body now => returns (plan_spec keys al form body now (short_of_ok (h.1 t).1))⟩

theorem mirror_returns : MirrorReturns :=
  ⟨fun d now w => (WP.spec_imp_exists (first_spec d now w)).imp fun _ h => h.1,
    fun m d now w => (WP.spec_imp_exists (next_spec m d now w)).imp fun _ h => h.1⟩

end Sylvanite.Impl.Tok
