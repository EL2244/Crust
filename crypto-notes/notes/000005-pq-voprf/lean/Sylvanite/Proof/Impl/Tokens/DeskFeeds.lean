import Sylvanite.Spec.Tokens.DeskFeeds
import Sylvanite.Proof.Impl.Tokens.Lists
import Sylvanite.Proof.Impl.Tokens.Dated
import Sylvanite.Proof.Impl.Tokens.DeskRefineListed
import Sylvanite.Proof.Impl.Tokens.DeskRefineKitKey
/-! The claims of Spec/Tokens/DeskFeeds.lean. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Impl Impl.Tok Keys
open Engine (completed)
set_option maxRecDepth 8000

def Short (d : directory.Directory) : Prop := (dirV d).WF ∧ (dirV d).json.length + 8 ≤ 65536

variable {w : U64} {k : U16} {D L : ℕ}

theorem checked_next (x t h) : ∃ z : Option directory.Directory, (∀ d ∈ z, Short d) ∧
    (checked w k D L).next x t h = (updated w k (D + 300) (L + 3600) (w.val + (L + 3600))).next z (t + L) h := by
  refine ⟨_, ?_, rfl⟩
  intro d e
  obtain ⟨y, -, e⟩ := Option.mem_bind_iff.1 e
  split at e
  · rename_i p
    split at e
    · cases e; exact ⟨of_ok (read_directory_wf y) (val_some p) _ rfl, ‹_›⟩
    · cases e
  · cases e

theorem checked_reached {h} (H : (checked w k D L).Reached h) : (updated w k (D + 300) (L + 3600) (w.val + (L + 3600))).Reached h := by
  induction H with
  | init => exact Lists.Reached.next (L := updated ..) none L .init
  | @next h x t _ ih => obtain ⟨z, -, e⟩ := checked_next (w := w) (k := k) (D := D) (L := L) x t h; exact e ▸ .next z _ ih

theorem checked_sound (hs : D + L < 82500) (ho : L + 3600 < w.val) : (checked w k D L).Sound w.val (L + 3600) k := by
  intro h H
  obtain ⟨a, b⟩ := updated_sound w k (D + 300) (L + 3600) _ (by generalize w.val = v; omega) (ho.trans_le (le_max_left ..)) h (checked_reached H)
  refine ⟨a, fun x t => ?_⟩
  obtain ⟨z, -, e⟩ := checked_next (w := w) (k := k) (D := D) (L := L) x t h
  exact e ▸ b z _

theorem publish_served {d now h m} (i : m ∈ publish w k d now h) : m ∈ h ∨ m.served = d := by
  rcases publish_cases w k d now h with e | ⟨y, e, -, ⟨-, f, -⟩ | ⟨z, q, -, f⟩⟩ <;> rw [e] at i
  · exact .inl i
  all_goals refine (List.mem_cons.1 i).symm.imp_right ?_; rintro rfl
  · have g := gives_of (first_spec ..) f
    simp only [Dir.first] at g
    split_ifs at g
    exact (dirV_inj (congrArg Dir.Mirror.served (Option.some.inj g))).symm
  · exact (mirror_rules _ _ _ _ _ f).2.1

theorem next_short {x t} {h : (checked w k D L).H} (s : ∀ m ∈ h.2, Short m.served) :
    ((checked w k D L).next x t h).1 = max h.1 (t + L) ∧ ∀ m ∈ ((checked w k D L).next x t h).2, Short m.served := by
  obtain ⟨z, a, e⟩ := checked_next (w := w) (k := k) (D := D) (L := L) x t h
  rw [e]
  refine ⟨rfl, ?_⟩
  rcases z with _ | d
  · exact s
  simp only [updated]
  split
  · exact fun m i => (publish_served i).elim (s m) fun q => q ▸ a d rfl
  · exact s

theorem reached_short {p} (r : (published w k D L).Reached p) : p.2.1 = p.1 + L ∧ ∀ m ∈ p.2.2, Short m.served := by
  induction r with
  | init => exact ⟨(Nat.zero_add _).symm, nofun⟩
  | @next p x _ ih =>
    rcases x with t | x
    · simp only [Feed.pass, Sum.elim_inl]
      split
      · have := next_short (x := none) (t := t) ih.2
        exact ⟨this.1.trans (by omega), this.2⟩
      · exact ih
    · have := next_short (x := x) (t := p.1) ih.2
      exact ⟨this.1.trans (by simp [ih.1, Feed.pass]), this.2⟩

theorem read_written {d x} (s : Short d) (e : json.write_directory d = ok x) {y : Str} (q : y.val = x.val) :
    json.read_directory y = ok (.Ok d) := by
  have a := of_ok (write_directory_spec d (by have := s.2; scalar_tac)) e
  obtain ⟨r, p, v, -⟩ := WP.spec_imp_exists (read_directory_spec y)
  rw [q, a, readDirectory_json s.1 (by have := s.2; omega)] at v
  rcases r with z | _
  · rw [p, dirV_inj (Option.some.inj v)]
  · cases v

theorem written_len {d x} (s : Short d) (e : json.write_directory d = ok x) : x.val.length + 8 ≤ 65536 := by
  have a := of_ok (write_directory_spec d (by have := s.2; scalar_tac)) e
  replace a := congrArg List.length a
  rw [bytesV_len] at a
  exact a ▸ s.2

theorem get_dated {δ δ' : U64} {y : Str} {x : Cl.V} {rest} (l : y.length ≤ 2 ^ 30) (e : lists.dated δ y = ok x)
    (q : bytes.get64 x.deref = ok (some (δ', rest))) : δ' = δ ∧ rest.val = y.val := by
  have a := of_ok (dated_spec δ y l) e
  have b := (of_ok (get64_spec _) q).2.2
  rw [deref_list, a] at b
  obtain ⟨c, d⟩ := List.append_inj b (by simp [be])
  exact ⟨UScalar.eq_of_val_eq (be_inj δ'.bv.isLt δ.bv.isLt c.symm), (bytesV_inj.1 d).symm⟩

theorem dates : Dates := by
  intro c began x hP he
  unfold InDate
  set e := began.val - began.val % c.period.val + c.period.val
  have k : desk.CLOSE.val = 7200 ∧ desk.DAY.val = 86400 := by simp [global_simps]
  have m := Nat.mod_le began.val c.period.val
  have : desk.timely c began x.deref ⦃ b => b ↔ ∃ δ rest, bytes.get64 x.deref = ok (some (δ, rest)) ∧
      e ≤ δ.val + c.window.val + 7200 ∧ δ.val ≤ e + 86400 ⦄ := by
    unfold desk.timely
    obtain ⟨o, p, -⟩ := WP.spec_imp_exists (get64_spec x.deref)
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have s := Impl.Tok.sat_add j c.period
    simp only [lift, bind_tc_ok, p]
    generalize core.num.U64.saturating_add j c.period = E at s ⊢
    have s : E.val = e := by omega
    rcases o with _ | ⟨δ, rest⟩
    · simp
    dsimp only
    step as ⟨y, hy⟩
    have s₁ := Impl.Tok.sat_add δ c.window
    have s₂ := Impl.Tok.sat_add E desk.DAY
    rw [k.2, s, min_eq_left (Nat.le_sub_one_of_lt he)] at s₂
    rw [k.1, s] at hy
    have z : y.val ≤ (core.num.U64.saturating_add δ c.window).val ↔ e ≤ δ.val + c.window.val + 7200 := by
      rw [s₁, le_min_iff, and_iff_left (show y.val ≤ 2 ^ 64 - 1 from Nat.le_sub_one_of_lt y.bv.isLt), hy, Nat.sub_le_iff_le_add]
    have inj (p : U64 → Prop) : (∃ δ' rest', some (δ, rest) = some (δ', rest') ∧ p δ') ↔ p δ :=
      ⟨by rintro ⟨_, _, ⟨⟩, h⟩; exact h, fun h => ⟨_, _, rfl, h⟩⟩
    split <;> rename_i q <;> rw [UScalar.le_equiv, z] at q <;> rw [WP.spec_ok, inj fun δ => e ≤ δ.val + c.window.val + 7200 ∧ δ.val ≤ e + 86400]
    · simp only [decide_eq_true_eq, UScalar.le_equiv, s₂, q, true_and]
    · simp [q]
  obtain ⟨b, p, v⟩ := WP.spec_imp_exists this
  refine ⟨b, ?_, v⟩
  simp only [desk.filed, p, bind_tc_ok]
  cases b <;> rfl

theorem completed_eq (c : accept.Config) : (completed c).period = c.period ∧ (completed c).window = c.window := by
  unfold completed; cases (val (kind.kind c.kind.value)).join <;> exact ⟨rfl, rfl⟩

open Cl Visits in
theorem listing_eq {Λ} {F : Feed Λ} {P k ok v o c p n x} (i) (hc : Consistent F D P k ok v o) (hl : F.Lawful v) (r : F.Reached p) (y : ok c)
    (hp : c.period.val = P) (h32 : P ≤ 2 ^ 32) (hk : kindV (completed c).kind = k) (t : F.Timely D c p n x) :
    ∃ d, Λ.Read p.2 d n ∧ listing c i n x = (Client.requestUrl (cfgV (completed c)) (dirV d).uri).map fun u =>
      ((Dir.current ⟨dirV d, 0⟩ k.value (n / P * P)).filter (n / P * P + 2 * P ≤ ·.na), u) := by
  obtain ⟨a, b, du, lt, z, ev, fz, pass⟩ := t
  obtain ⟨len, δ, rest, d, _, u, g, rd, rfl, sh⟩ := hl p r z fz
  replace sh := gives_of (shipped_spec ..) sh
  rw [(Dir.shipped_some sh).1] at sh
  generalize u.val = v at *
  have big := hc.2.2.2.1
  have wv : (completed c).window.val = v := (completed_eq c).2 ▸ hc.2.2.2.2 c y
  have pv : (completed c).period.val = P := (completed_eq c).1 ▸ hp
  have nv : (reading n 0 0).val = n := Nat.mod_eq_of_lt (show n + 0 + 0 < 2 ^ 64 by omega)
  have md := Nat.mod_le n P
  obtain ⟨bb, e, q⟩ := dates (completed c) (reading n 0 0) z (by omega) (by rw [nv, pv]; omega)
  cases bb
  · cases Result.ok_injective (pass.symm.trans e)
  obtain ⟨_, _, g', u, -⟩ := q.1 rfl
  cases Result.ok_injective (g.symm.trans g')
  rw [nv, pv, wv] at u; rw [hp] at du
  refine ⟨d, hc.2.1 p r n a b d z δ rest fz g rd (by omega), ?_⟩
  have s := get64_spec z.deref
  rw [g, WP.spec_ok] at s
  have ev' : Ind.plain (.Bytes z) = .bytes (be 8 δ.val ++ Engine.bv rest) := by
    rw [← s.2.2]; simp [Ind.plain, eventV, Client.BEvent.plain, Client.Event.map]
  have ln : (be 8 δ.val ++ Engine.bv rest).length ≤ Client.maxList := by
    rw [← s.2.2]; simpa [Client.maxList] using len
  have rv := c_read_directory rest
  rw [rd, WP.spec_ok] at rv
  have ls : Cl.L.list (be 8 δ.val ++ Engine.bv rest) v n = .ok ⟨dirV d, 0⟩ := by
    dsimp only
    rw [List.take_left' (length_be ..), List.drop_left' (length_be ..), beVal_be _ _ δ.bv.isLt, if_neg (by simp [length_be]),
      if_neg (by unfold Client.top; omega), ← rv]
    simp only [Option.elim, sh]; rfl
  have bg : Client.begun (cfgV (completed c)) n = n / P * P := by
    have := Nat.div_add_mod' n P; change n - n % (completed c).period.val = _; rw [pv]; omega
  have tl : Client.till (cfgV (completed c)) n = n / P * P + 2 * P := by
    have := Nat.div_mul_le_self n P
    unfold Client.till Client.top; rw [bg]; change min (_ + 2 * (completed c).period.val) _ = _; rw [pv]; omega
  dsimp only at ls
  have w' : (cfgV (completed c)).window = v := wv
  have k' : (cfgV (completed c)).kind = k := hk
  simp only [listing, handed, ev, pass, Impl.Tok.Engine.val_ok, Option.getD_some, ev', Client.step, Client.orStop, Client.Event.toBytes,
    if_pos ln, Client.listed, Client.plan, w', ls]
  cases Client.requestUrl (cfgV (completed c)) (dirV d).uri
  · rfl
  · simp only [Client.lasting, bg, tl, k']; rfl

theorem alike_of {Λ} {F : Feed Λ} {P k ok v o} (hc : Consistent F D P k ok v o) (hl : F.Lawful v) : F.Alike D P k ok := by
  intro p p' r la c y hp h32 hk kc i i' n n' x x' e t t'
  have up : F.Reached p' ∧ ∀ d n, Λ.Read p.2 d n → Λ.Read p'.2 d n := by
    clear t'
    induction la with
    | refl => exact ⟨r, fun _ _ => id⟩
    | @tail q _ _ s ih =>
      obtain ⟨z, rfl⟩ := s
      refine ⟨ih.1.next z, fun d n h => ?_⟩
      have m := (hc.1 _ ih.1.lists).2
      have h := ih.2 d n h
      rcases z with u | z <;> simp only [Feed.pass, Sum.elim_inl, Sum.elim_inr]
      · split
        · cases F.tick; exacts [h, (m ..).1 _ _ h]
        · exact h
      · exact (m ..).1 _ _ h
  obtain ⟨d, a, q⟩ := listing_eq i hc hl r y hp h32 kc t
  obtain ⟨d', a', q'⟩ := listing_eq i' hc hl up.1 y hp h32 kc t'
  replace a := up.2 _ _ a
  have C := (hc.1 _ up.1.lists).1
  have pos : 0 < P := by have := hc.2.2.2.1; omega
  have kv : (typ k).val = k.value := by revert hk; generalize k = k; revert k; decide
  let s : U64 := .ofNatCore (n / P * P) (by have := Nat.div_mul_le_self n P; have := t.2.2.2.1; simp; omega)
  have sv : s.val = n / P * P := U64.ofNatCore_val_eq _
  have one {d d' m m'} (a : Λ.Read p'.2 d m) (a' : Λ.Read p'.2 d' m') (u : m / P = n / P) (u' : m' / P = n / P) {z}
      (h : z ∈ (Dir.current ⟨dirV d, 0⟩ k.value (n / P * P)).filter (n / P * P + 2 * P ≤ ·.na)) :
      z ∈ (Dir.current ⟨dirV d', 0⟩ k.value (n / P * P)).filter (n / P * P + 2 * P ≤ ·.na) := by
    obtain ⟨h, l⟩ := Option.filter_eq_some_iff.1 h
    obtain ⟨g, eg, vg⟩ := WP.spec_imp_exists (current_spec ⟨d⟩ (typ k) s)
    rw [kv, sv] at vg
    obtain ⟨g, rfl, rfl⟩ := Option.map_eq_some_iff.1 (vg.trans h)
    have := C.period a a' (sv ▸ u ▸ Nat.div_mul_le_self ..) (sv ▸ u' ▸ Nat.div_mul_le_self ..)
      (by rw [sv, ← u']; exact Nat.lt_div_mul_add pos) hc.2.2.1 eg (sv ▸ of_decide_eq_true l)
    have := of_ok (current_spec ..) this
    rw [kv, sv] at this
    exact Option.filter_eq_some_iff.2 ⟨this.symm, l⟩
  rw [q, q', ← e, show (dirV d').uri = (dirV d).uri from congrArg (fun u : Cl.V => bytesV u.val) (C.uri _ _ _ _ a' a),
    Option.ext fun z => ⟨one a a' rfl e.symm, one a' a e.symm rfl⟩]

theorem oneList_sound : OneListSound := fun w D P k ok hP hw =>
  have c : Consistent (oneList w) D P k ok w.val 0 := ⟨fixed_sound w _, fun _ _ _ _ _ d _ _ _ ⟨_, d', _, _, i, a, b⟩ a' b' _ => by
    cases Result.ok_injective (a.symm.trans a'); cases Result.ok_injective (b.symm.trans b'); exact i,
    Nat.zero_le _, hP, fun c h => congrArg _ (hw c h)⟩
  ⟨c, fun p r x ⟨l, d, δ, rest, i, a, b⟩ => let ⟨_, s⟩ := fixed_shipped r.lists d i; ⟨l, δ, rest, d, _, w, a, b, rfl, s⟩⟩

theorem published_sound : PublishedSound := by
  intro w D L P k ok hP hw h₁ h₃
  have c : Consistent (published w (typ k) D L) D P k ok w.val (L + 3600) := by
    refine ⟨checked_sound h₃ h₁, fun p r n a b d => ?_, by omega, hP, fun c h => congrArg _ (hw c h)⟩
    obtain ⟨t, s⟩ := reached_short r
    rintro x δ rest ⟨δ', y, l, m, q, i, E, j, f, z, e⟩ c c' o
    have sm := s m (by simp [E])
    obtain ⟨rfl, v⟩ := get_dated (by have := written_len sm z; simp [Slice.length]; omega) e c
    obtain rfl : d = m.served := core.result.Result.Ok.inj (Result.ok_injective (c'.symm.trans (read_written sm z (v.trans (deref_list _)))))
    exact ⟨p.1 + L, l, m, q, t.ge, by omega, by omega, E, rfl, le_trans ((UScalar.le_equiv ..).1 j) i,
      fun z hz => by have := (UScalar.le_equiv ..).1 (f z hz); generalize w.val = u at *; omega⟩
  refine ⟨c, fun p r x ⟨δ, y, l, m, q, i, E, j, f, z, e⟩ => ?_⟩
  have mem : m ∈ p.2.2 := by simp [E]
  have sm := (reached_short r).2 m mem
  have ly := written_len sm z
  have lx : y.deref.length ≤ 2 ^ 30 := by simp [Slice.length]; omega
  have vz := of_ok (dated_spec δ y.deref lx) e
  replace vz := congrArg List.length vz
  obtain ⟨o, go, vo⟩ := WP.spec_imp_exists (get64_spec x.deref)
  rcases o with _ | ⟨δ', rest⟩
  · simp [be, Slice.length] at vz vo; omega
  obtain ⟨rfl, vr⟩ := get_dated lx e go
  refine ⟨by simp [be, Slice.length] at vz ⊢; omega, _, rest, _, ⟨m.served⟩, w, go, read_written sm z (vr.trans (deref_list _)), rfl, ?_⟩
  obtain h | ⟨h, -⟩ := updated_hist (checked_reached r.lists)
  · simp [h] at mem
  · exact no_refusal _ _ m w h mem le_rfl

end Sylvanite.Tok.Desk
