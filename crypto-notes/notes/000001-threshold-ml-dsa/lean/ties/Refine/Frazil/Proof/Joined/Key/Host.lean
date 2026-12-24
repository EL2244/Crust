import Refine.Frazil.Proof.Joined.Keygen
/-! # The coordinator of key generation runs on -/
noncomputable section
namespace Refine.Frazil.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open frazil.profile (Profile)
open frazil.keygen (Layout)
open seed_engine.program (Plan Program Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open seed_engine.keys (Keys)
open frazil.keygen (Host)
variable [X : Ext] {aes : Cipher} {k : Keys} {K : keygen.Keygen} {T : Profile → Prop}

/-- The coordinator holds a row of the kind T, and a plan of the script F or a relay on it. -/
structure Hosting (T : Profile → Prop) (F : Profile → seed_engine.keys.Terms → Result (Keygen.Outcome (Plan × Layout))) (H : Host) : Prop where
  fixed : T H.profile ∧ Serves H.terms H.profile
  plan : ∀ G ∈ H.plan, Plain G ∧ Lays H.profile H.layout G ∧ F H.profile H.terms = .ok (.Ok (G, H.layout))
  relay : ∀ v ∈ H.relay, ∃ G x, Plain G ∧ Lays H.profile H.layout G ∧ Coordinates G v x ∧ (∀ n ∈ x.next, Heard G x.publics n) ∧
    F H.profile H.terms = .ok (.Ok (G, H.layout))
abbrev Leads := Hosting Listed Keygen.planned
variable {F} {H : Host}
theorem Hosting.next (E : Engine) (W : Words64) (h : Hosting T F H) (row : Loose H.profile) (m) : ∃ a H', Host.round H m = .ok (a, H') ∧ Hosting T F H' := by
  have S := Keygen.Proof.relays H row h.fixed.2 m
  have refused {e} (t : Host.round H m ⦃ r H' => r = .Err e ∧ H' = { H with plan := none, relay := none } ⦄) :
      ∃ a H', Host.round H m = .ok (a, H') ∧ Hosting T F H' :=
    let ⟨⟨a, H'⟩, e, t⟩ := spec_imp_exists t; ⟨a, H', e, t.2 ▸ ⟨h.fixed, fun _ a => (Option.not_mem_none _ a).elim, fun _ a => (Option.not_mem_none _ a).elim⟩⟩
  cases ev : H.relay with
  | some v =>
    obtain ⟨G, x, pl, la, co, he, pn⟩ := h.relay v ev
    obtain ⟨⟨y, v'⟩, e1, ma, co'⟩ := spec_imp_exists (((E.relays W G pl).2 v x co).1 m)
    obtain ⟨⟨a, H'⟩, e, -, rfl⟩ := spec_imp_exists (S.1 v y v' ev e1)
    refine ⟨a, _, e, h.fixed, h.plan, fun u hu => ?_⟩
    obtain out | _ := y
    swap
    · cases hu
    cases hu
    cases ec : (coordinate G x (owned m.val)).1 with
    | error _ => rw [ec] at ma; cases ma
    | ok _ => exact ⟨G, _, pl, la, co', coordinate_heard pl he ec, pn⟩
  | none =>
    have S := S.2 ev
    cases ep : H.plan with
    | none => exact refused (S.1 (.inl ep))
    | some G =>
      by_cases c : m.val.length = H.terms.n.val
      swap
      · exact refused (S.1 (.inr c))
      have S := S.2 G ep c
      by_cases c' : ∃ x ∈ m.val, x.val.length ≠ 64
      · exact refused (S.1 c')
      push Not at c'
      obtain ⟨pl, la, pn⟩ := h.plan G ep
      have n := row.sizes
      have lt : everyone H.profile < 2 ^ 32 := (Proof.everyone_lt _).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
      let q : seed_engine.name.Request := ⟨arr 64#usize (fix 64 (Keygen.standIn H.profile H.terms)), H.setup, Script.set (everyone H.profile), 0#u32,
        .new U8, .from (m.val.attach.map fun x => .from x.1.val (by simpa using c' x.1 x.2)) (by simp)⟩
      let id : Array U8 64#usize := arr 64#usize (fix 64 (rid q []))
      obtain ⟨v, e1, co⟩ := spec_imp_exists ((E.relays W G pl).1 id)
      obtain ⟨⟨a, H'⟩, e, -, rfl⟩ := spec_imp_exists (S.2 q id v
        ((bytes_arr ..).trans (ofFn_fix _ _ (by simp [Keygen.standIn, digest, Refine.Mldsa.read]))) rfl (Nat.mod_eq_of_lt lt) rfl rfl
        (by simp [q]) ((bytes_arr ..).trans (ofFn_fix _ _ (by simp [rid, digest, Refine.Mldsa.read]))) e1)
      refine ⟨a, _, e, h.fixed, fun _ a => (Option.not_mem_none _ a).elim, ?_⟩
      rintro _ ⟨⟩
      exact ⟨G, _, pl, la, co, by rintro _ ⟨⟩ q _ t; omega, pn⟩
theorem Leads.round (E : Engine) (W : Words64) (_ho : Keygen.Hosts) (h : Leads H) (m) : ∃ a H', Host.round H m = .ok (a, H') ∧ Leads H' :=
  Hosting.next E W h h.fixed.1.toLoose m
theorem Hosting.ends (E : Engine) (W : Words64) (h : Hosting T F H) (row : Loose H.profile) {v} (hv : v ∈ H.relay) : ∃ c, seed_engine.relay.Relay.ended v = .ok c ∧
    (c = true → Keygen.HasRho v.publics.val H.layout ∧ Keygen.HasT v.publics.val H.layout) := by
  obtain ⟨G, x, pl, la, co, he, -⟩ := h.relay v hv
  obtain ⟨c, e, t⟩ := spec_imp_exists ((E.relays W G pl).2 v x co).2.1
  refine ⟨c, e, fun hc => ?_⟩
  have he := he _ (t.1 hc)
  have there {u ring c t} (T : Opened G u ring c t) : (x.publics u.val).There :=
    let ⟨_, q, a, b, d, e⟩ := T.last pl; he q a (by omega) e u b
  refine ⟨has_rho co.publics la.rho.1 (there la.rho), has_t row la co.publics fun y hy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  exact there (la.t.2 k hk)

theorem Leads.ended (E : Engine) (W : Words64) (h : Leads H) {v} (hv : v ∈ H.relay) : ∃ c, seed_engine.relay.Relay.ended v = .ok c ∧
    (c = true → Keygen.HasRho v.publics.val H.layout ∧ Keygen.HasT v.publics.val H.layout) := Hosting.ends E W h h.fixed.1.toLoose hv
theorem host_new (E : Engine) (W : Words64) (p t setup) (cv : Covered p) :
    ∃ a, Host.new p t setup = .ok a ∧ ∀ H, a = .Ok H → Hosting OnAllSets Keygen.plannedOn H := by
  obtain ⟨x, e, t'⟩ := spec_imp_exists (plannedOn_ok E larger W p t cv)
  obtain ⟨a, ea, ta⟩ := spec_imp_exists ((Keygen.Proof.startsOn_holds W).2.2.1 p t setup x e)
  refine ⟨a, ea, ?_⟩
  rintro H rfl
  obtain ⟨G, l⟩ | _ := x
  swap
  · cases ta
  obtain ⟨⟨⟩, -, a⟩ := ta
  obtain ⟨u, -, b, -, c⟩ := t' _ _ rfl
  exact ⟨⟨u, a⟩, by rintro _ ⟨⟩; exact ⟨b.plain, c, e⟩, fun _ a => (Option.not_mem_none _ a).elim⟩
theorem hosted_leads (E : Engine) (W : Words64) (h : Hosted H) : Hosting OnAllSets Keygen.plannedOn H := by
  induction h with
  | new p t setup H cv e => obtain ⟨a, e', t⟩ := host_new E W p t setup cv; exact t H (ok_eq (e'.symm.trans e))
  | round H m r H' _ e ih => obtain ⟨a, H'', e', t⟩ := ih.next E W ih.fixed.1.toLoose m; cases ok_eq (e'.symm.trans e); exact t

end Refine.Frazil.Joined.Key
