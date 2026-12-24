import LedgerRules.SingleDevice
import LedgerRules.ScreenDeterminesPages
/-! The user's test is a test on what is drawn. -/
namespace LedgerRules.ChainCircuits.SingleDevice
open List DefaultFormat DevicePress TransparentLane _root_.Lane
theorem sep : ∀ {a b r s : List Nat}, 12 ∉ a → 12 ∉ b → a ++ 12 :: r = b ++ 12 :: s → a = b ∧ r = s
  | [], [], _, _, _, _, e => ⟨rfl, (cons.inj e).2⟩
  | [], _ :: _, _, _, _, n, e => (n ((cons.inj e).1 ▸ .head _)).elim
  | _ :: _, [], _, _, n, _, e => (n ((cons.inj e).1 ▸ .head _)).elim
  | _ :: _, _ :: _, _, _, n, m, e => have h := sep (fun x => n (.tail _ x)) (fun x => m (.tail _ x)) (cons.inj e).2; ⟨by rw [(cons.inj e).1, h.1], h.2⟩
theorem flat_inj {α β} {f : α → List β} {k} (l : ∀ a, (f a).length = k + 1) : ∀ {u v : List α}, (∀ a ∈ u, ∀ b ∈ v, f a = f b → a = b) → u.flatMap f = v.flatMap f → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, _, e | _ :: _, [], _, e => by have := congrArg length e; simp only [flatMap_cons, flatMap_nil, length_append, l, length_nil] at this; omega
  | a :: _, b :: _, i, e => have h := append_inj e ((l a).trans (l b).symm)
    by rw [i _ (.head _) _ (.head _) h.1, flat_inj l (fun x m y n => i x (.tail _ m) y (.tail _ n)) h.2]
theorem rows_inj : ∀ {u v : List (List Nat)} {r s}, u.length = v.length → (∀ x ∈ u ++ v, ∀ n ∈ x, n < 256 ^ 32) →
    (u.flatMap fun r => 78 :: (r.flatMap (le 32)).flatMap DefaultFormat.hex ++ [12]) ++ r = (v.flatMap fun r => 78 :: (r.flatMap (le 32)).flatMap DefaultFormat.hex ++ [12]) ++ s → u = v ∧ r = s
  | [], [], _, _, _, _, e => ⟨rfl, e⟩
  | a :: u, b :: v, _, _, n, k, e => by
    simp only [flatMap_cons, cons_append, append_assoc, nil_append, cons.injEq, true_and] at e
    have q : ∀ l : List Nat, 12 ∉ l.flatMap DefaultFormat.hex := fun l m => by obtain ⟨_, _, m⟩ := mem_flatMap.1 m; have := hex_print _ _ m; omega
    obtain ⟨x, y⟩ := sep (q _) (q _) e
    have x := flat_inj (k := 31) (fun _ => le_len) (fun x m y n e => by
        have := le_inj _ _ _ e; rwa [Nat.mod_eq_of_lt (k a (by simp) x m), Nat.mod_eq_of_lt (k b (by simp) y n)] at this)
      (hex_inj _ _ (fun z m => by rcases mem_append.1 m with m | m <;> obtain ⟨_, _, m⟩ := mem_flatMap.1 m <;> exact le_lt _ m) x)
    have y := rows_inj (u := u) (v := v) (Nat.succ.inj n) (fun z m => k z (by simp at m ⊢; tauto)) (by simpa using y)
    exact ⟨by rw [x, y.1], y.2⟩
theorem draw_yes {P : ChainCircuits.Par} (on : ∀ c, P.off c = false) {k} {s t : Screen} (a : s.fit) (b : t.fit) (f : ∀ p ∈ s.pages ++ t.pages, ScreenPages.Fit k p) (e : s.draw P = t.draw P) :
    s.told = t.told ∧ s.pages = t.pages ∧ ∀ act, yes s act = yes t act := by
  have wi : ∀ {a b : W4}, a.toNat = b.toNat → a = b := fun {a b} e => by rw [← W4.ofNat_toNat a, e, W4.ofNat_toNat]
  simp only [Screen.fit, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at a b
  obtain ⟨r, e⟩ := rows_inj (u := s.rows) (v := t.rows) rfl (fun x m => (mem_append.1 m).elim (a.1 x) (b.1 x)) e
  have q : ∀ l : List Nat, 12 ∉ l.flatMap (esc P) := fun l m => by
    obtain ⟨_, _, m⟩ := mem_flatMap.1 m; simp only [esc, on, Bool.false_or] at m; split at m
    · next h => cases mem_singleton.1 m; cases h
    · rcases mem_cons.1 m with m | m; cases m; have := hex_print _ _ m; omega
  obtain ⟨m, e⟩ := sep (q _) (q _) (cons.inj e).2
  have m := esc_inj on _ _ (fun z m => by rcases mem_append.1 m with m | m <;> obtain ⟨_, _, m⟩ := mem_flatMap.1 m <;> obtain ⟨y, _, rfl⟩ := mem_map.1 m <;> exact y.toNat_lt) m
  have e := drawK_inj (fun a b e => wi (by rwa [Nat.mod_eq_of_lt (W4.toNat_lt a), Nat.mod_eq_of_lt (W4.toNat_lt b)] at e)) on f e
  obtain ⟨_, _, _, l, _, _⟩ := s; obtain ⟨_, _, _, l', _, _⟩ := t
  simp only [Screen.rows, cons.injEq] at r
  obtain ⟨⟨rfl, d, h⟩, rfl, r1, r2, r3, -⟩ := r
  cases e; cases wi d; cases (map_inj_right fun _ _ => wi).1 h
  refine ⟨rfl, rfl, fun act => ?_⟩
  rcases l with _ | x <;> rcases l' with _ | y <;> simp only [Option.toList, map_cons, map_nil, flatMap_cons, flatMap_nil, append_nil, cons.injEq, reduceCtorEq, Option.all_some, decide_eq_true_eq] at r1 r2 r3 m a b
  rfl
  have : ∀ L : LMeans, L.ok x = L.ok y := fun L => by
    rw [LMeans.ok, LMeans.ok, r1.1, r1.2.2.1, show x.1.rest = y.1.rest by omega, (map_inj_right fun _ _ => UInt8.toNat_inj.1).1 m,
      flat_inj (k := 1) (fun _ => rfl) (fun _ _ _ _ e => by simp only [cons.injEq] at e; exact Prod.ext e.1 e.2.1) r2,
      flat_inj (k := 3) (fun _ => rfl) (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ e => by simpa using e) r3]
  rcases act with ⟨_, _ | _, _ | _⟩ | ⟨_, _, _ | _⟩ | _ <;> simp only [yes, Screen.names, Screen.spent, Option.any_some, this]
end LedgerRules.ChainCircuits.SingleDevice
#print axioms LedgerRules.ChainCircuits.SingleDevice.draw_yes
