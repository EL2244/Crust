import Refine.RimeEarned.Witness.Host.Steps
import Refine.RimeEarned.Witness.Session.Fixed
import Refine.RimeEarned.Statement.HostRuns
import Refine.RimeEarned.Proof.HostHistory
/-! # The translated host runs to a response at row 10 -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned RimeCapped Plain Witness
namespace Hosted
set_option maxRecDepth 100000
local instance : rime_earned.Ext := outside psi
theorem psi_computes : Computes psi := computes ⟨toy_sized.identity, toy_sized.sign, toy_sized.ek, toy_sized.enc, toy_sized.dec⟩
theorem claims {y w} (h : History psi rowOf y w) : ∃ M H, HostClaims psi M H y w.host := by
  obtain ⟨S, H, -, HC, Hn⟩ := hosts_all psi psi_computes
  exact ⟨_, H, HC _ _ (h.tied HC Hn).1⟩
theorem eb {k : ℕ} (hk : k < 6) : bytes (toSlice (ask grp k)).val = ask grp k := toSlice_bytes (big (by have := all_short k hk; omega))
theorem lb {k : ℕ} (hk : k < 6) : (toSlice (ask grp k)).length = (ask grp k).length := by rw [Slice.length, ← bytes_length, eb hk]
theorem ef : bytes fresh.val = fr := toArray_bytes (by simp)
def zeros : Array U8 64#usize := toArray _ (Z 64)
theorem e64 : bytes zeros.val = Z 64 := toArray_bytes (Z_length _)
/-- The translated host y stands for h, with grants of 10 and these counts. -/
def At (y : host.Host) (w : Host.Ledger) (h : Host) (com att res : ℕ) : Prop :=
  History psi rowOf y w ∧ w.host = h ∧ w.granted (w.keyOf (Z 64)) = 10 ∧ w.com (Z 64) = com ∧ w.att (Z 64) = att ∧ w.res (Z 64) = res
def Reach (h : Host) (com att res : ℕ) : Prop := ∃ y w, At y w h com att res
theorem At.request {y w h h' com att res k z} (R : At y w h com att res) (hk : k < 6) (hl : h.slots.length ≤ 1)
    (e : h.request psi (Z 32) fr 2 (ask grp k) = (.ok z, h')) : ∃ v y' w', y.request nought fresh 2#u64 (toSlice (ask grp k)) = ok (.Ok v, y') ∧
      Same v z ∧ At y' w' h' (com + 5 * h.begun h' (Z 64)) (att + 5 * h.passed h' (Z 64) 2)
        (res + ((ask grp k).length - 73) / 2 * h.passed h' (Z 64) 6) := by
  obtain ⟨t, rfl, g, rfl, rfl, rfl⟩ := R
  obtain ⟨M, H, c⟩ := claims t
  have l : (toSlice (ask grp k)).length < 2 ^ 31 := (lb hk).trans_lt (all_short k hk)
  obtain ⟨⟨r, y'⟩, er, a, -⟩ := spec_imp_exists (c.request nought fresh 2#u64 (toSlice (ask grp k)) (by omega) l)
  have e' : w.host.request psi (bytes nought.val) (bytes fresh.val) (2#u64).val (bytes (toSlice (ask grp k)).val) = (.ok z, h') := by
    rw [nought_bytes, ef, eb hk]; exact e
  rw [e'] at a
  cases r with
  | Err _ => exact a.elim
  | Ok v => exact ⟨v, y', _, er, a, t.request _ _ _ _ _ _ h' (by omega) l er (congrArg Prod.snd e'), rfl, g, rfl, rfl, by rw [← lb hk]⟩
theorem Reach.request {h h' com att res k z a b} (R : Reach h com att res) (hk : k < 6) (hl : h.slots.length ≤ 1)
    (e : h.request psi (Z 32) fr 2 (ask grp k) = (.ok z, h')) (ha : h.begun h' (Z 64) = a) (hb : h.passed h' (Z 64) 2 = b)
    (hc : h.passed h' (Z 64) 6 = 0) : Reach h' (com + 5 * a) (att + 5 * b) res := by
  obtain ⟨_, _, R⟩ := R
  obtain ⟨_, _, _, _, _, t⟩ := R.request hk hl e
  rw [ha, hb, hc, Nat.mul_zero, Nat.add_zero] at t
  exact ⟨_, _, t⟩
theorem Reach.expire {h com att res} (R : Reach h com att res) : Reach (h.expire (Z 32) (Z 64)) com att res := by
  obtain ⟨y, w, t, rfl, g⟩ := R
  obtain ⟨M, H, c⟩ := claims t
  obtain ⟨y', e, -⟩ := spec_imp_exists (c.expire nought zeros)
  exact ⟨y', _, t.expire _ _ _ e, by rw [nought_bytes, e64], g⟩
theorem move {y h h' m n} (t : History psi rowOf y ⟨h, m, n, 0, 0, 0⟩) (e : h = h') : History psi rowOf y ⟨h', m, n, 0, 0, 0⟩ := e ▸ t
theorem start : ∃ p, Live a1 0 p ∧ Reach (HH p 10 []) 0 0 0 := by
  obtain ⟨p, ep, hp⟩ := started a1
  obtain ⟨x, hx⟩ := group_exists
  obtain ⟨s, hs⟩ := signer_exists psi_computes hx (l := 0) (by norm_num)
  obtain ⟨_, _, -, -, Hn⟩ := hosts_all psi psi_computes
  obtain ⟨y₀, e₀, -⟩ := spec_imp_exists (Hn nought nought ⟨1#usize, 1#usize, 1#usize, 2147483648#usize⟩)
  have t₀ := History.new (φ := psi) (rowOf := rowOf) _ _ _ (fun _ => a1.g.key) _ e₀
  obtain ⟨_, _, c⟩ := claims t₀
  obtain ⟨⟨_, y₁⟩, e₁, -⟩ := spec_imp_exists (c.admit nought (show 0 < _ by norm_num))
  have t₁ := move (t₀.admit _ _ _ (show 0 < _ by norm_num) e₁) (.trans (by rw [nought_bytes]; try rfl) admits)
  obtain ⟨_, _, c⟩ := claims t₁
  have n : (((Process.new (Z 32) (Z 32)).admit (Z 32)).keys).length < 2 ^ 30 := by simp [Process.admit, Process.new]
  obtain ⟨⟨_, y₂⟩, e₂, -⟩ := spec_imp_exists (c.takeUp s _ 1#u64 hs n)
  have t₂ := move (t₁.takeUp s a1 1#u64 _ _ hs rfl rfl n e₂) (takes ep)
  obtain ⟨_, _, c⟩ := claims t₂
  have n₂ : p.keys.length < 2 ^ 30 := by
    have := congrArg (·.2.keys.length) ep
    simp [Process.takeUp, Process.admit, Process.new, Process.key] at this
    omega
  obtain ⟨⟨r, y₃⟩, e₃, a, -⟩ := spec_imp_exists (c.grant nought zeros 10#u64 n₂)
  have t₃ := move (t₂.grant _ _ _ _ _ n₂ e₃) (.trans (by rw [nought_bytes, e64]; try rfl) (congrArg Prod.snd (grants hp)))
  obtain ⟨u, rfl⟩ : ∃ u, r = .Ok u := by
    have g : Gives (· = ·) r (Host.grant ⟨p, ⟨1,1,1,2147483648⟩, [⟨Z 32, fun _ => none, []⟩], [], [], [], false⟩ (bytes nought.val) (bytes zeros.val) 10).1 := a
    rw [nought_bytes, e64, grants hp] at g
    cases r with
    | Ok u => exact ⟨u, rfl⟩
    | Err _ => exact g.elim
  obtain ⟨_, _, c⟩ := claims t₃
  obtain ⟨⟨_, y₄⟩, e₄, -⟩ := spec_imp_exists (c.install nought zeros blank)
  have t₄ := move (t₃.install _ _ _ _ _ e₄) (.trans (congrArg Prod.snd
    (congr (congr (congrArg _ nought_bytes) e64) (toSlice_bytes (big (by simp))))) (installs hp))
  obtain ⟨_, _, c⟩ := claims t₄
  obtain ⟨y₅, e₅, -⟩ := spec_imp_exists (c.approveMessage zeros empty empty (show 0 < _ by norm_num))
  have t₅ := t₄.approveMessage _ _ _ _ (show 0 < _ by norm_num) e₅
  obtain ⟨_, _, c⟩ := claims t₅
  obtain ⟨y₆, e₆, -⟩ := spec_imp_exists (c.approveSet zeros 131071#u64 (show 0 < _ by norm_num))
  refine ⟨p, hp, y₆, _, t₅.approveSet _ _ _ (show 0 < _ by norm_num) e₆, ?_, by simp [Host.Ledger.new], rfl, rfl, rfl⟩
  rw [e64, empty_bytes]; simp [Host.approveMessage, Host.approveSet, HH]
theorem passed_one {p p' r r' s s'} (step : ℕ) : (HH p r [s]).passed (HH p' r' [s']) (Z 64) step =
    if s.gid = Z 64 ∧ s.state.waits = step ∧ s.replies.length < s'.replies.length then 1 else 0 := by
  simp [Host.passed, HH, List.countP_cons]
theorem passed_nil {p r h' step} : (HH p r []).passed h' (Z 64) step = 0 := by simp [Host.passed, HH]
theorem begun_one {p p' r r' s} (e : s.gid = Z 64) : (HH p r []).begun (HH p' r' [s]) (Z 64) = 1 := by simp [Host.begun, HH, e]
theorem begun_same {p p' r r' s s'} : (HH p r [s]).begun (HH p' r' [s']) (Z 64) = 0 := by simp [Host.begun, HH]
theorem later {p p' r s k x reply} (hk : 0 < k ∧ k < 6) (ha : s.account = Z 32) (hc : s.cm = Z 64) (hg : s.gid = Z 64)
    (hw : s.state.waits = k + 1) (hr : s.replies.map (·.1) = (List.range k).map key)
    (hs : (HH p r [s]).step psi (Z 32) (Z 64) 0 (ask grp k) s.state = (.next x reply, p')) :
    ∃ s', (HH p r [s]).request psi (Z 32) fr 2 (ask grp k) = (.ok reply, HH p' r [s']) ∧
      (∀ n, (HH p r [s]).passed (HH p' r [s']) (Z 64) n = if k + 1 = n then 1 else 0) ∧ s'.account = Z 32 ∧ s'.cm = Z 64 ∧
      s'.gid = Z 64 ∧ s'.state = x ∧ s'.replies.map (·.1) = (List.range (k + 1)).map key := by
  obtain ⟨s', e', a', c', g', t', r'⟩ := go (fresh := fr) (k := k) hk ha hc hw (fun y hy => by
    have : y.1 ∈ s.replies.map (·.1) := List.mem_map_of_mem hy
    rw [hr] at this; obtain ⟨i, hi, e⟩ := List.mem_map.1 this
    rw [List.mem_range] at hi; rw [← e]; exact keys_ne i (by omega) k hk.2 (by omega)) (hg ▸ hs)
  exact ⟨s', e', fun n => by simp [passed_one, hg, hw, r'], a'.trans ha, c'.trans hc, g'.trans hg, t',
    by rw [r', List.map_append, hr, List.range_succ, List.map_append]; rfl⟩
theorem opens {p n r com att res} (hp : Live a1 n p) (hn : n ≤ 5) (hr : 5 ≤ r) (R : Reach (HH p r []) com att res) :
    ∃ p' x vw s, Live a1 (n + 5) p' ∧ (∀ j < 5, Flat (x j)) ∧ Reach (HH p' (r - 5) [s]) (com + 5) (att + 5) res ∧ s.account = Z 32 ∧
      s.cm = Z 64 ∧ s.gid = Z 64 ∧ s.state = .opened (opened a1 131071 x vw) ∧ s.replies.map (·.1) = (List.range 2).map key := by
  obtain ⟨p₁, x, s, e, l, f, ha, hc, hg, hs, hrep⟩ := begin hp hr
  have R₁ := R.request (k := 0) (by norm_num) (Nat.zero_le _) e (begun_one hg) passed_nil passed_nil
  obtain ⟨o, p₂, eo, ⟨vw, rfl⟩, l₂⟩ := ok1.open l hn x
  obtain ⟨s', e', q, a'⟩ := later (k := 1) (p := p₁) (r := r - 5) (p' := p₂) (x := .opened (opened a1 131071 x vw)) (reply := reply grp 1)
    (by norm_num) ha hc hg (by rw [hs]; rfl) (by rw [hrep]; rfl) (by
    rw [hs]; exact st_open (row_eq l) set_eq (List.mem_singleton.2 rfl) named_eq file_eq 
      ((congrFun (congrFun (congrFun (congrFun (congrFun (congrFun e_open _) _) _) _) _) _).trans eo))
  have R₂ := R₁.request (k := 1) (by norm_num) le_rfl e' begun_same (q 2) (q 6)
  exact ⟨p₂, x, vw, s', l₂, f, by simpa using R₂, a'⟩
theorem ready : ∃ h h', Reach h 10 10 0 ∧ h.slots.length ≤ 1 ∧ h.request psi (Z 32) fr 2 (ask grp 5) = (.ok (reply grp 6), h') ∧
    ∀ n, h.passed h' (Z 64) n = if 5 + 1 = n then 1 else 0 := by
  obtain ⟨p₀, l₀, R₀⟩ := start
  obtain ⟨p₁, -, -, s₁, l₁, -, R₁, a₁, c₁, -⟩ := opens l₀ (by norm_num) (by norm_num) R₀
  have R₁' := R₁.expire
  rw [show (HH p₁ (10 - 5) [s₁]).expire (Z 32) (Z 64) = HH p₁ 5 [] by simp [Host.expire, HH, a₁, c₁]] at R₁'
  obtain ⟨p, x, vw, s₂, l, f, R₂, a₂, c₂, g₂, t₂, r₂⟩ := opens l₁ le_rfl le_rfl R₁'
  obtain ⟨_, _, er, k, vw', rfl, hk₃⟩ := ok1.refine l f vw
  obtain ⟨s₃, e₃, q₃, a₃, c₃, g₃, t₃, r₃⟩ := later (k := 2) (p := p) (r := 5 - 5) (p' := p) (x := .refined (refined a1 131071 k vw'))
    (reply := reply grp 2) (by norm_num) a₂ c₂ g₂ (by rw [t₂]; rfl) r₂ (by
    rw [t₂]; exact st_refine (d := opened a1 131071 x vw) file_eq 
      ((congrFun (congrFun (congrFun (congrFun (congrFun e_refine _) _) _) _) _).trans er))
  obtain ⟨_, _, ev, k', vw'', mu, rfl, hk₄⟩ := ok1.reveal l hk₃ vw'
  obtain ⟨s₄, e₄, q₄, a₄, c₄, g₄, t₄, r₄⟩ := later (k := 3) (p := p) (r := 5 - 5) (p' := p) (x := .revealed ⟨refined a1 131071 k' vw'', mu⟩)
    (reply := reply grp 3) (by norm_num) a₃ c₃ g₃ (by rw [t₃]; rfl) r₃ (by
    rw [t₃]; exact st_reveal (row_eq l) msg_eq (List.mem_singleton.2 rfl) 
      ((congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun e_reveal _) _) _) _) _) _) _).trans ev))
  obtain ⟨_, _, es, w, y, rfl, hw, hy⟩ := ok1.sign l hk₄ vw'' mu
  obtain ⟨s₅, e₅, q₅, a₅, c₅, g₅, t₅, r₅⟩ := later (k := 4) (p := p) (r := 5 - 5) (p' := p) (x := .flagged (flagged a1 131071 vw'' w))
    (reply := reply grp 4) (by norm_num) a₄ c₄ g₄ (by rw [t₄]; rfl) r₄ (by
    rw [t₄]; exact st_sign ((congrFun (congrFun (congrFun (congrFun e_sign _) _) _) _).trans es))
  obtain ⟨z, p', ea, -⟩ := ok1.respond l hw hy vw''
  obtain ⟨s₆, e₆, q₆, -⟩ := later (k := 5) (p := p) (r := 5 - 5) (p' := p') (x := .flagged z) (reply := reply grp 6)
    (by norm_num) a₅ c₅ g₅ (by rw [t₅]; rfl) r₅ (by
    rw [t₅]; exact st_respond ((congrFun (congrFun (congrFun (congrFun e_respond _) _) _) _).trans ea))
  have R₅ := ((R₂.request (by norm_num) le_rfl e₃ begun_same (q₃ 2) (q₃ 6)).request (by norm_num) le_rfl e₄ begun_same (q₄ 2)
    (q₄ 6)).request (by norm_num) le_rfl e₅ begun_same (q₅ 2) (q₅ 6)
  exact ⟨_, _, by simpa using R₅, le_rfl, e₆, q₆⟩
end Hosted
open Hosted in
theorem hostRuns : HostRuns := by
  obtain ⟨h, h', ⟨y, w, R⟩, l, e, q⟩ := ready
  obtain ⟨v, y', w', er, a, t', rfl, g', -, a', r'⟩ := R.request (by norm_num) l e
  obtain ⟨t, rfl, g, c, b, r⟩ := R
  refine ⟨outside psi, psi, psi_computes, rowOf, Z 64, y, w, _, _, _, _, v, y', w', ten_mem, rfl, t, g, c, b, r, er, ?_, by rw [q]; rfl, t', g',
    by simpa [q] using a', by simpa [q, ask_length, body] using r'⟩
  rw [nought_bytes, ef, eb (by norm_num), show bytes v.val = _ from a]; exact e
end Refine.RimeEarned
