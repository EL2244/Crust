import Sylvanite.Proof.Impl.Tokens.ClientSame
import Sylvanite.Proof.Impl.Tokens.ClientForget
import Sylvanite.Proof.Defs.Tokens.Older
/-! The claims of Proof/Defs/Tokens/Older.lean. -/
open Aeneas Aeneas.Std Result ENNReal sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Keys Sylvanite.Tok.Client Final.Model Objects
set_option linter.unusedSectionVars false

private theorem ok_eq {α} {x : Result α} {u v} (a : x = ok u) (b : x = ok v) : u = v :=
  of_ok (p := (u = ·)) (a ▸ (WP.spec_ok _).2 rfl) b

variable {c : ℕ → accept.Config} {T : ℕ → Prop}

theorem keeps : Runs.Keeps := by
  intro c o old new hr ha
  obtain ⟨o', h⟩ := reach_rel hr
  obtain ⟨x, a', hx⟩ := h.swapW ha
  have g := (h.reach.at a').1
  rw [← h.pos] at g
  cases pp : o.pos <;> rw [pp] at g
  case ForgetSwap =>
    obtain ⟨w, a, b⟩ := h.emptied (by rw [← h.pos, pp]; rfl) ha
    exact ⟨w, a, .inl ⟨byte_eq (h.op ▸ g.2.2), b⟩⟩
  case AddSwap =>
    have n : o.op = 1#u8 := byte_eq (h.op ▸ g.2.2.1.1)
    obtain ⟨_, w', _, _, _, _, -, -, -, -, e, -⟩ := rust_walletOk c o old new hr ha n
    exact ⟨w', e, .inr (.inl n)⟩
  case TakeSwap z =>
    obtain ⟨-, op, -, p, _, w', ⟨⟨-, nw, -⟩, m, hv⟩, pk, e⟩ := g
    obtain ⟨rfl, rfl⟩ := Action.swapW.inj e
    have live := h.live nw
    obtain ⟨y, w, q, rfl, n1, e1, ok⟩ := h.wallet m
    obtain rfl := vec_inj q
    obtain ⟨w₁, e3, q3⟩ := ok_of (c_read_wallet new.deref)
    rw [deref_val', ← vV_eq] at q3
    have sb := pick_sub (cfgV c).kind.value p (walletV w).held
    obtain ⟨a₀, b₀, s1, -, s3⟩ := pick_split pk
    generalize (walletV w).version + 1 = v at *
    generalize (pick (cfgV c).kind.value p (walletV w).held).2 = rest at *
    have : decWallet (Wallet.bytes ⟨v, rest⟩) = some ⟨v, rest⟩ := by
      rw [decWallet, Wallet.bytes, Rec.readWallet_enc ⟨by simp only [top] at hv ⊢; omega, ?_, ?_⟩]
      · simp only [Option.map_some, List.map_map]; congr; exact List.map_id' _
      · have := sb.length_le; simp [walletV] at this ⊢; scalar_tac
      · intro t ht
        obtain ⟨t, hm, rfl⟩ := List.mem_map.1 ht
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (sb.subset hm)
        exact row_ok g (ok.2 _ (List.mem_map_of_mem hg))
    rw [hx, this] at q3
    obtain ⟨w₂, rfl, q4⟩ := Option.map_eq_some_iff.1 q3
    obtain ⟨a, t, e4, rfl, q⟩ := List.map_eq_append_iff.1 s1
    obtain ⟨z', b, rfl, -, rfl⟩ := List.map_eq_cons_iff.1 q
    refine ⟨w₂, e3, .inr (.inr ⟨w, a, z', b, byte_eq (h.op ▸ op), n1, e1, e4, ?_⟩)⟩
    apply List.map_injective_iff.2 credV_inj
    rw [show w₂.held.val.map credV = rest from congrArg Wallet.held q4, s3, ← List.map_append, List.filter_map]
    exact congrArg _ (List.filter_congr fun y _ => by simp [live])
  case KeyOld => rcases g with ⟨-, -, -, e | ⟨e, -⟩⟩ <;> cases e
  case BeginSwap => obtain ⟨-, -, -, _, _, -, -, e⟩ := g; cases e
  case DueSwap | KeySwap | Post | RefundSwap => obtain ⟨⟨_, _, e⟩, -⟩ := g; cases e
  case Finalize => obtain ⟨⟨_, e⟩, -⟩ := g; cases e
  all_goals cases g.1

/-- An event of the operation under way is a move in the log. -/
theorem cur_log {l : (Runs.objects c).Log} {i o a ev} (ho : Runs.after (c i) ((Runs.objects c).moves l i) = some o)
    (m : (a, ev) ∈ o.cur) : ∃ r, (i, .got ev) :: r <:+ l ∧ (Runs.objects c).last r i = a := by
  induction l generalizing o with
  | nil => obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ho; cases m
  | cons x l ih =>
    obtain ⟨j, mv⟩ := x
    have up : ∀ {o}, Runs.after (c i) ((Runs.objects c).moves l i) = some o → (a, ev) ∈ o.cur →
        ∃ r, (i, .got ev) :: r <:+ (j, mv) :: l ∧ (Runs.objects c).last r i = a := fun x y =>
      (ih x y).imp fun _ z => ⟨z.1.trans (List.suffix_cons ..), z.2⟩
    by_cases q : j = i
    · subst q
      rw [moves_self] at ho
      obtain ⟨o', e, e'⟩ := Option.bind_eq_some_iff.1 ho
      cases mv <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e'
      · cases m
      · rcases List.mem_cons.1 m with m | m
        · cases m; exact ⟨l, List.suffix_rfl, by simp only [last, Runs.objects] at e ⊢; rw [e]; rfl⟩
        · exact up e m
    · exact up (moves_ne q mv l ▸ ho) m

theorem issued_mono {l l' i j u e n z} (h : l <:+ l') (ij : (c j).issuer = (c i).issuer) :
    Runs.Issued c T l j u e n z → Runs.Issued c T l' i u e n z :=
  fun ⟨k, o, d, a, b, ⟨r, x, y⟩, z⟩ => ⟨k, o, d, a, b.trans ij, ⟨r, x.trans h, y⟩, z⟩

theorem input_inj {k d e x} {t : Token} (w : t.WF) (hd : d.length = 32) (h : Runs.Input k d e x) (q : t.input = x) :
    t.kind = k.kind.value.val ∧ t.keyId = sha256 (Runs.str e.key) := by
  obtain ⟨n, hn, rfl⟩ := h
  have := Token.enc_inj (t' := ⟨_, n, d, sha256 (Runs.str e.key), t.auth⟩) w
    ⟨by show k.kind.value.val < _; scalar_tac, hn, hd, length_sha256 _, w.2.2.2.2⟩ (by rw [Token.enc, q]; rfl)
  rw [this]; exact ⟨rfl, rfl⟩

theorem parts_inj {x y : record.Held} (h : Runs.parts x = Runs.parts y) : credV x = credV y := by
  simp only [Runs.parts, Prod.mk.injEq] at h
  have := Token.enc_inj (pair_wf x) (pair_wf y) (congrArg₂ (· ++ ·) h.1 h.2.1)
  show credOf (_, _, _) = credOf (_, _, _)
  rw [show tokenV x.token = tokenV y.token from this, show vV x.extensions = vV y.extensions from h.2.2.1, h.2.2.2]

theorem carried : Runs.Carried := by
  intro c T l i x r hc st
  induction hn : r.length using Nat.strong_induction_on generalizing i x r with
  | _ n ih =>
  rintro ti ⟨b, w, rd, e, hx⟩
  rcases st i b r ti rd with z | ⟨j, r', old, hr, tj, ij, a⟩
  · have := of_ok (c_read_wallet b.deref) e
    rw [deref_val', z] at this
    obtain ⟨_, q, q'⟩ := Option.map_eq_some_iff.1 this.symm
    cases q
    rw [List.map_eq_nil_iff.1 (congrArg Wallet.held q').symm] at hx; cases hx
  obtain ⟨o, eo, -⟩ := after_rel (hc j) ((Runs.objects c).moves r' j)
  have act : o.act = .Swap 2#u8 old b := by simp only [last, Runs.objects] at a eo; rw [eo] at a; exact a
  have R := reach_after (hc j) eo
  have back : ∀ w₀ y, (.Read 2#u8, .Bytes old) ∈ o.cur → record.read_wallet old.deref = ok (some w₀) → y ∈ w₀.held.val →
      ∃ e n, Runs.Issued c T r i (tokenV y.token).input e n y.ends.val ∧ y.token.kind = e.kind ∧
        bytesV y.token.key_id.val = sha256 (Runs.str e.key) := fun w₀ y m e₀ hy => by
    obtain ⟨q, s, la⟩ := cur_log eo m
    have s' := s.trans hr
    obtain ⟨e, n, u, v⟩ := ih _ (by have := s'.length_le; simp at this; omega) j y q rfl tj
      ⟨old, w₀, ⟨s'.trans ((List.suffix_cons ..).trans rd.1), la⟩, e₀, hy⟩
    exact ⟨e, n, issued_mono ((List.suffix_cons ..).trans s') ij u, v⟩
  obtain ⟨w', e', k⟩ := keeps _ o old b R act
  cases ok_eq e e'
  rcases k with ⟨-, k⟩ | k | ⟨w₀, p, y, q, -, m, e₀, k, k'⟩
  · rw [k] at hx; cases hx
  · obtain ⟨w₀, w', d, en, dg, tag, cur, inp, m, e₀, e', ch, -, k⟩ := rust_walletOk _ o old b R act k
    cases ok_eq e e'
    have := List.mem_map_of_mem (f := Runs.parts) hx
    rw [k] at this
    rcases List.mem_append.1 (List.mem_of_mem_drop this) with u | u
    · obtain ⟨y, hy, q⟩ := List.mem_map.1 u
      obtain rfl : y = x := credV_inj (parts_inj q)
      exact back _ _ m e₀ (List.mem_filter.1 hy).1
    · obtain ⟨t, ht, u⟩ := List.getElem_of_mem u
      rw [List.getElem_zipWith] at u
      simp only [Runs.parts, Prod.mk.injEq] at u
      obtain ⟨_, _, -, -, rfl⟩ := ch
      obtain ⟨a1, a2⟩ := input_inj (pair_wf x) (length_sha256 _) (inp _ (List.getElem_mem _)) u.1.symm
      exact ⟨en, _, ⟨j, o, d, tj, ij, ⟨r', hr, eo⟩, cur, rfl, u.2.2.2, u.1 ▸ List.getElem_mem _, _, u.1 ▸ inp _ (List.getElem_mem _)⟩,
        (UScalar.eq_of_val_eq a1).trans cur.2.2.2.2.symm, a2⟩
  · rw [k'] at hx
    refine back _ _ m e₀ (k ▸ ?_)
    have := (List.mem_filter.1 hx).1
    simp only [List.mem_append, List.mem_cons] at this ⊢; tauto

theorem shown_under : Runs.ShownUnder := by
  rintro c T l i o t hc st ti ⟨ho, wf, _, ext, a, e0⟩
  obtain ⟨-, t', ext', e1, wf', kd, -, z⟩ := rust_showOk _ _ _ (reach_after (hc i) ho) a
  obtain rfl : t = t' := by
    have e := e0.symm.trans e1
    simp only [headerOf, List.append_assoc, List.append_cancel_left_eq] at e
    exact Token.enc_inj wf wf' (b64_injective (List.append_inj_left e
      (by rw [length_b64, length_b64, wf.length_enc, wf'.length_enc])))
  obtain ⟨-, old, _, w, _, _, x, _, m, -, e2, -, e3, -, ⟨k, lv⟩, tl, rfl, -⟩ := z
  · obtain ⟨r, s, la⟩ := cur_log ho m
    obtain ⟨e, n, u, a1, a2⟩ := carried c T l i x r hc st ti ⟨old, w, ⟨s, la⟩, e2, by simp [e3]⟩
    have ⟨_, _, _, _, _, _, cur, en, ez, _⟩ := u
    exact ⟨e, n, _, issued_mono ((List.suffix_cons ..).trans s) rfl u, a1 ▸ k, a2, en ▸ (listed_of cur).2, lv, ez ▸ cur.2.2.1, tl⟩

private theorem before {P n n' : ℕ} (h : n' < min (n - n % P + 2 * P) (2 ^ 64 - 1))
    (g : min (n - n % P + 2 * P) (2 ^ 64 - 1) < min (n' - n' % P + 2 * P) (2 ^ 64 - 1)) :
    n - n % P + P = n' - n' % P ∧ min (n - n % P + 2 * P) (2 ^ 64 - 1) = n - n % P + 2 * P ∧ n < n - n % P + P := by
  have e (x : ℕ) : x - x % P = P * (x / P) := by have := Nat.div_add_mod x P; omega
  have a : P * (n / P) < P * (n' / P) := by rw [← e, ← e]; omega
  have b : P * (n' / P) < P * (n / P + 2) := by rw [Nat.mul_add, ← e, ← e]; omega
  have p : 0 < P := Nat.pos_of_ne_zero fun z => by simp [z] at a
  have c : n' / P = n / P + 1 := by have := Nat.lt_of_mul_lt_mul_left a; have := Nat.lt_of_mul_lt_mul_left b; omega
  have := Nat.mod_lt n p
  have := Nat.mod_le n P
  refine ⟨by rw [e, e, c, Nat.mul_succ], by omega, by omega⟩

theorem shows_read {k P Read l i o t} (h : Runs.Shows c T l k P Read i o t) : ∃ e a j u d, a + P = Runs.begun (c i) o ∧
    Runs.Issued c T l i t.input e a (a + 2 * P) ∧ t.keyId = sha256 (Runs.str e.key) ∧ Runs.Current (c j) u d e ∧
    (c j).kind.value = k ∧ Read d.listed u.now.val ∧ Runs.begun (c j) u = a ∧ Runs.till (c j) u = a + 2 * P ∧ u.now.val < a + P := by
  obtain ⟨e, a, z, x, hk, id, -, p, -, q⟩ := shown_under c T l i o t h.ok h.stocked h.own.1 h.shows
  have ⟨j, u, d, tj, ij, v, cur, ea, ez, _⟩ := x
  have kj := cur.2.2.2.2.symm.trans (hk.trans h.own.2)
  obtain ⟨U, pj⟩ := h.home j tj ij kj
  have pi := (h.home i h.own.1 rfl h.own.2).2
  have ea' := ea
  have ez' := ez
  simp only [Runs.till, Runs.begun, pj, pi] at ea' ez' q
  obtain ⟨b1, b2, b3⟩ := before (ez' ▸ p) (ez' ▸ q)
  rw [ea'] at b1 b2 b3 ez'
  obtain rfl : z = a + 2 * P := ez'.symm.trans b2
  exact ⟨e, a, j, u, d, by rw [Runs.begun, pi]; exact b1, x, id, cur, kj, U.given u d v cur.1, ea, ez, b3⟩

theorem one_shown : Runs.OneShown := by
  intro w lag k P Read S c T l i o t c' T' l' i' o' t' H hl h h' q
  obtain ⟨e, a, j, u, d, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := shows_read h
  obtain ⟨e', a', j', u', d', b1, b2, b3, b4, b5, b6, b7, -, b9⟩ := shows_read h'
  obtain rfl : a = a' := by omega
  obtain rfl := same_of H a4 b4 a5 b5 a6 b6 (a7.trans b7.symm) (by omega)
  exact ⟨e, a, H.mem _ _ a6 _ (listed_of a4).1, a1, a2, b2, a3, b3.trans a3.symm⟩

end Sylvanite.Impl.Tok.Cl
