import Sylvanite.Proof.Impl.Tokens.DeskRefineBase
import Sylvanite.Proof.Impl.Tokens.DeskRealCode
/-!
For a refill that starts clear of the ends of its period, what the machine makes of a list does not depend on the lead
of the clock, and a key that it takes from the list meets `Selects` for that period.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

theorem typ_eq (k : Kind) : typ k = .ofNatCore (k.value % 65536) (Nat.mod_lt _ (by decide)) := by
  apply UScalar.eq_of_val_eq; rw [U16.ofNatCore_val_eq]; rfl

theorem Settings.sound {c lead} (h : Settings Z c lead) : Sound (completed c) := by
  have p := h.period
  have := Z.sound.2.2.2.1
  refine ⟨by simpa [cfgV] using h.ok.issuer, by simpa [cfgV] using h.ok.cells.1, fun x hx => ?_, ?_⟩
  · obtain ⟨a, b⟩ := h.ok.cells.2 (cellV x) (List.mem_map_of_mem hx)
    refine ⟨by simp [cellV] at a; scalar_tac, ?_⟩
    split at b
    · obtain ⟨_, -, -, -, b⟩ := b; simp [cellV] at b; scalar_tac
    · have := congrArg List.length b; simp [cellV] at this; simp [this]
  · change (completed c).period.val = _ ∧ _ at p; omega

/-- The result of the step from the list, at the reading `n`. -/
def Listed (c : Client.Config L) (i n : ℕ) (old new : Bytes) (ev : Ev) : Except RErr (Option Entry × Bytes) → Prop
  | .error e => Client.step c {} (.list (Client.plan c 1 i n) old new) ev = Client.stop {} (errV e)
  | .ok y => Client.step c {} (.list (Client.plan c 1 i n) old new) ev =
      ({}, .dueSwap { Client.plan c 1 i n with key := y.1, url := y.2 }, .swap 0 old new)

theorem url_le {c : Client.Config L} (h : Client.ConfigOk c) {u y} (e : Client.requestUrl c u = .ok y) : y.length ≤ 2 ^ 18 := by
  have := h.base; have := h.requestUrl
  unfold Client.requestUrl at e
  split_ifs at e <;> cases e <;> simp [ascii] <;> omega

theorem url_err {c : Client.Config L} {u e} (h : Client.requestUrl c u = .error e) : e = .directory := by
  unfold Client.requestUrl at h; split_ifs at h <;> cases h <;> rfl

section
variable {B : Client.Lib} {c : Client.Config B} {m p o w t}
private theorem listed_err {e} (h : B.list t c.window p.now = .error e) :
    (Client.listed c m p o w t : Client.Next B Unit Unit Stock) = Client.stop m e := by simp only [Client.listed, h]
private theorem listed_uri {d e} (h : B.list t c.window p.now = .ok d) (u : Client.requestUrl c (B.consUri d) = .error e) :
    (Client.listed c m p o w t : Client.Next B Unit Unit Stock) = Client.stop m e := by simp only [Client.listed, h, u]
private theorem listed_ok {d y} (h : B.list t c.window p.now = .ok d) (u : Client.requestUrl c (B.consUri d) = .ok y) :
    (Client.listed c m p o w t : Client.Next B Unit Unit Stock) =
      (m, .dueSwap { p with key := Client.lasting c p d, url := y }, .swap 0 o w) := by simp only [Client.listed, h, u]
end

/-- Two texts with the same directory and dates that pass. -/
theorem listed_two {c : Client.Config L} (hc : Client.ConfigOk c) (hk : c.kind = Z.k) (hp : c.period = Z.P ∧ Z.P ≤ 2 ^ 32)
    {h : Λ.H} {i n n' δ δ' : ℕ} {rest : Slice U8} (old new) (e : n / Z.P = n' / Z.P) (b : n < 2 ^ 63 ∧ n' < 2 ^ 63)
    (d : δ < 2 ^ 64 ∧ δ' < 2 ^ 64) (t : n ≤ δ + c.window ∧ n' ≤ δ' + c.window)
    (r : ∀ d, json.read_directory rest = .ok (.Ok d) → Λ.Read h d n) :
    ∃ y, Listed c i n old new (.bytes (be 8 δ ++ bv rest)) y ∧ Listed c i n' [] [] (.bytes (be 8 δ' ++ bv rest)) y ∧
      ∀ z, y = .ok z → z.2.length ≤ 2 ^ 18 ∧ ∀ k ∈ z.1, L.entryOk k = true ∧ k.kind = Z.k.value ∧ Selects Z.P Z.k h (n / Z.P) k.key := by
  have pos : 0 < Z.P := by have := Z.sound.2.2.2.1; omega
  have bg (n : ℕ) : Client.begun c n = n / Z.P * Z.P := by
    have := Nat.div_add_mod' n Z.P; unfold Client.begun; rw [hp.1]; omega
  have le (n : ℕ) := Nat.div_mul_le_self n Z.P
  have ls {n δ} (d : δ < 2 ^ 64) (b : n < 2 ^ 63) (t : n ≤ δ + c.window) : L.list (be 8 δ ++ bv rest) c.window n =
      (readDirectory (bv rest)).elim (.error .malformed) fun d => Client.orElse .directory (Dir.shipped d c.window) := by
    dsimp only
    rw [List.take_left' (length_be ..), List.drop_left' (length_be ..), beVal_be _ _ (by simpa using d), if_neg (by simp [length_be]),
      if_neg (by unfold Client.top; omega)]
  have tl : Client.till c n' = Client.till c n := by unfold Client.till; rw [bg, bg, e]
  by_cases len : 8 + rest.val.length ≤ Client.maxList
  swap
  · exact ⟨.error .Malformed, by simp [Listed, Client.step, Client.orStop, Client.Event.toBytes, length_be, len, errV],
      by simp [Listed, Client.step, Client.orStop, Client.Event.toBytes, length_be, len, errV], nofun⟩
  have st {n δ} (o w) : (Client.step c {} (.list (Client.plan c 1 i n) o w) (.bytes (be 8 δ ++ bv rest)) : Client.Next L Unit Unit Stock) =
      Client.listed c {} (Client.plan c 1 i n) o w (be 8 δ ++ bv rest) := by
    simp [Client.step, Client.orStop, Client.Event.toBytes, length_be, len]
  have l₁ := ls d.1 b.1 t.1
  have l₂ := ls d.2 b.2 t.2
  generalize hx : (readDirectory (bv rest)).elim (.error .malformed) (fun d => Client.orElse .directory (Dir.shipped d c.window)) = x at l₁ l₂
  rcases x with x | x
  · obtain ⟨y, rfl⟩ : ∃ y, errV y = x := by
      rcases q : readDirectory (bv rest) with _ | v <;> rw [q] at hx
      · cases hx; exact ⟨.Malformed, rfl⟩
      · rcases q' : Dir.shipped v c.window with _ | _ <;> simp only [Option.elim, Client.orElse, q'] at hx <;> cases hx
        exact ⟨.Directory, rfl⟩
    exact ⟨.error y, (st ..).trans (listed_err l₁), (st ..).trans (listed_err l₂), nofun⟩
  rcases q : Client.requestUrl c (L.consUri x) with y | y
  · obtain rfl := url_err q
    exact ⟨.error .Directory, (st ..).trans (listed_uri l₁ q), (st ..).trans (listed_uri l₂ q), nofun⟩
  refine ⟨.ok (Client.lasting c (Client.plan c 1 i n) x, y), (st ..).trans (listed_ok l₁ q), ((st ..).trans (listed_ok l₂ q)).trans ?_, ?_⟩
  · simp only [Client.plan, Client.lasting, bg, tl, e]; rfl
  rintro _ ⟨⟩
  refine ⟨url_le hc q, fun k hk' => ?_⟩
  obtain ⟨u, v⟩ := Option.filter_eq_some_iff.1 hk'
  obtain ⟨o, eo, vo⟩ := WP.spec_imp_exists (c_read_directory rest)
  rcases o with dd | _
  swap; · rw [← vo] at hx; cases hx
  let a : U64 := .ofNatCore (n / Z.P * Z.P) (by have := le n; simp; omega)
  have av : a.val = n / Z.P * Z.P := U64.ofNatCore_val_eq _
  simp only [Client.plan, bg, hk] at u v
  obtain ⟨y, p, m, kk, rfl⟩ := Visits.picked (hk ▸ hc.kind) (n := a) eo hx (av ▸ u)
  have wf := (readDirectory_wf vo.symm).1.2.2 _ (List.mem_map_of_mem m)
  refine ⟨(Dir.entryOk_iff wf.2.2.2).2 wf, kk, dd, n, y, a, r _ eo, rfl, av, typ_eq _ ▸ p, ?_, rfl⟩
  have v := of_decide_eq_true v
  simp only [Client.till, bg, hp.1, Client.top, entryV] at v
  have := le n
  rw [Nat.add_mul]; omega

/-- What the clerk hands over, with and without the lead. -/
theorem listed_same {c lead} (hs : Settings Z c lead) {p : ℕ × Λ.H} (re : Z.F.Reached p) (lt : p.1 < 2 ^ 62) {x : Reply}
    (ad : Z.F.Admits p x) {i began} (old new) (b : began ≤ p.1 + 300 ∧ p.1 ≤ began + 3600) (l3 : lead ≤ 3000)
    (due : 3600 ≤ (began + lead) % Z.P ∧ (began + lead) % Z.P < Z.P - 7200) :
    let c' := cfgV (completed c)
    ∃ y, Listed c' i (began + lead) old new (handed c (began + lead) x) y ∧ Listed c' i began [] [] (handed c began x) y ∧
      ∀ z, y = .ok z → z.2.length ≤ 2 ^ 18 ∧ ∀ k ∈ z.1, L.entryOk k = true ∧ k.kind = Z.k.value ∧
        Selects Z.P Z.k p.2 ((began + lead) / Z.P) k.key := by
  intro c'
  have big := Z.sound.2.2.2.1
  have e : (began + lead) / Z.P = began / Z.P ∧ began % Z.P + lead = (began + lead) % Z.P := by
    have a := Nat.div_add_mod (began + lead) Z.P
    have : began = ((began + lead) % Z.P - lead) + Z.P * ((began + lead) / Z.P) := by omega
    have q : (began + lead) % Z.P - lead < Z.P := by omega
    constructor
    · conv_rhs => rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt q, zero_add]
    · conv_lhs => rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q]
      omega
  have v₁ : (reading (began + lead) 0 0).val = began + lead := reading_val (by omega)
  have v₂ : (reading began 0 0).val = began := reading_val (by omega)
  have fs := Z.sound.2.1 p re (began + lead) (by omega) (by have := hs.lead; omega)
  have fail (y : RErr) : ∃ y', Listed c' i (began + lead) old new (.failed (errV y)) y' ∧ Listed c' i began [] [] (.failed (errV y)) y' ∧
      ∀ z, y' = .ok z → z.2.length ≤ 2 ^ 18 ∧ ∀ k ∈ z.1, L.entryOk k = true ∧ k.kind = Z.k.value ∧
        Selects Z.P Z.k p.2 ((began + lead) / Z.P) k.key := ⟨.error y, rfl, rfl, nofun⟩
  have pv : (completed c).period.val = Z.P := hs.period.1
  have wv : (completed c).window.val = Z.w := hs.window
  have wc : (cfgV (completed c)).window = Z.w := hs.window
  unfold handed Feed.Admits at *
  · rcases q : x.ev with t | _ | _ | _ | y <;> simp only [desk.filed, Impl.Tok.Engine.val_ok, Option.getD_some]
    rotate_left
    · exact ⟨.error .Malformed, rfl, rfl, nofun⟩
    · exact ⟨.error .Malformed, rfl, rfl, nofun⟩
    · exact ⟨.error .Malformed, rfl, rfl, nofun⟩
    · exact fail y
    obtain ⟨b₁, e₁, s₁⟩ := WP.spec_imp_exists (timely_spec hs.sound (reading (began + lead) 0 0) (by omega) t.deref)
    obtain ⟨b₂, e₂, s₂⟩ := WP.spec_imp_exists (timely_spec hs.sound (reading began 0 0) (by omega) t.deref)
    rw [v₁, pv, wv] at s₁; rw [v₂, pv, wv] at s₂
    have := Nat.mod_le began Z.P
    rw [show began + lead - (began + lead) % Z.P = began - began % Z.P by omega, ← s₂] at s₁
    obtain rfl : b₁ = b₂ := Bool.eq_iff_iff.2 s₁
    rw [e₁, e₂]
    cases b₁
    · simp only [bind_tc_ok, Bool.false_eq_true, if_false, Impl.Tok.Engine.val_ok, Option.getD_some]; exact fail .Directory
    obtain ⟨δ, rest, g, u, -⟩ := s₂.1 rfl
    have r := get64_spec t.deref
    rw [g, WP.spec_ok] at r
    have ev : Ind.plain (.Bytes t) = .bytes (be 8 δ.val ++ bv rest) := by
      rw [← r.2.2]; simp [Ind.plain, eventV, Client.BEvent.plain, Client.Event.map]
    simp only [bind_tc_ok, if_true, Impl.Tok.Engine.val_ok, Option.getD_some, ev]
    exact listed_two hs.ok hs.kind hs.period old new e.1 ⟨by omega, by omega⟩ ⟨δ.bv.isLt, δ.bv.isLt⟩ ⟨by omega, by omega⟩
      fun d hd => fs d t δ rest (ad t q) g hd (by omega)

end Sylvanite.Tok.Desk
