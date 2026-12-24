import Gyre.Async.Proof.Arith.Base3
import Gyre.Async.Proof.Keys.LevelStep
open Gyre.Async.Arith Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game.Level
open Gyre.Async.Arith Gyre.Async.Base Classical
variable {α : Type} {out : (x : Call) → Coin.P x.Reply} (u : Public) (i : ℕ) (b : Blank) {o : Common.Out}

theorem step_set {s : St} {j : ℕ} {r : List Fq × St} (h : Arith.Leaf (s.step j) r) : r.2.set = s.set := by
  obtain ⟨a, -, rfl⟩ := leaf_map.1 h
  rfl

theorem resp_set (tr : Bytes) (x : Call) (s : St) (r : x.Reply × St) (h : Arith.Leaf (resp u b tr x s) r) :
    r.2.set = s.set := by
  cases x with
  | hash x => obtain ⟨a, -, rfl⟩ := leaf_map.1 h; rfl
  | step j => exact step_set h
  | message j m =>
    simp only [resp, Arith.respond] at h
    split at h
    · obtain ⟨a, -, h⟩ := leaf_bind.1 h
      rw [pure_bind] at h
      exact (step_set h).trans rfl
    · rw [leaf_pure.1 h]

theorem serve_set (tr : Bytes) (z : Coin.Prog Call Call.Reply α) (s : St) (r : α × St)
    (h : Arith.Leaf (z.serve (resp u b tr) s) r) : r.2.set = s.set := by
  induction z generalizing s with
  | ret a => rw [leaf_pure.1 h]
  | coin n k ih => obtain ⟨j, h⟩ := Base.leaf_coin.1 h; exact ih j s h
  | ask x k ih =>
    obtain ⟨a, ha, h⟩ := leaf_bind.1 h
    rw [ih _ _ h, resp_set u b tr x s a ha]

def draw : Coin.P Blank := box 5 (-4) 8 >>= fun s1 => box 6 (-4) 8 >>= fun s2 => Coin.unif Omega >>= fun ω => pure ⟨s1, s2, ω⟩

attribute [local irreducible] Coin.unif box prepare finish Arith.respond St.step lift

theorem get_noneR {g : Many} {κ : ℕ} (h : g.blank κ = none) :
    g.get κ = draw >>= fun b => pure (b, { g with blank := Function.update g.blank κ b }) := by
  simp only [Many.get, h, draw, bind_assoc, pure_bind]

theorem get_leaf {g : Many} {κ : ℕ} {r : Blank × Many} (h : Arith.Leaf (g.get κ) r) :
    r.2.order = g.order ∧ ∀ κ' ≠ κ, r.2.blank κ' = g.blank κ' := by
  cases hb : g.blank κ with
  | some b => simp only [Many.get, hb] at h; rw [leaf_pure.1 h]; exact ⟨rfl, fun _ _ => rfl⟩
  | none =>
    rw [get_noneR hb] at h
    obtain ⟨a, -, h⟩ := leaf_bind.1 h
    rw [leaf_pure.1 h]
    exact ⟨rfl, fun κ' hk => Function.update_of_ne hk ..⟩

theorem inner_leaf (h : ∀ x, out (.hash x) = Coin.call x) (x : Ask) (g : Many) (r : x.Reply × Many)
    (hr : Arith.Leaf (inner u out x g) r) : r.2.order = after g x ∧ ∀ κ ∉ after g x, r.2.blank κ = g.blank κ := by
  cases x with
  | hash x => obtain ⟨a, -, rfl⟩ := leaf_map.1 hr; exact ⟨rfl, fun _ _ => rfl⟩
  | commit κ c l x =>
    simp only [inner, many] at hr
    obtain ⟨a, -, rfl⟩ := leaf_map.1 hr; exact ⟨rfl, fun _ _ => rfl⟩
  | omega κ =>
    simp only [inner, many, passed_none, lift_out h] at hr
    obtain ⟨a, ha, hr⟩ := leaf_bind.1 hr
    obtain ⟨h1, h2⟩ := get_leaf ha
    rw [leaf_pure.1 hr]
    simp only [after]
    by_cases hn : κ ∈ g.order
    · simp only [hn, not_true, if_false] at h1 h2 ⊢
      exact ⟨h1, fun κ' hk => h2 κ' fun e => hk (e ▸ hn)⟩
    · simp only [hn, not_false_iff, if_true] at h1 h2 ⊢
      exact ⟨h1, fun κ' hk => h2 κ' fun e => hk (by simp [e])⟩
  | tee κ => simp only [inner, many] at hr; rw [leaf_pure.1 hr]; exact ⟨rfl, fun _ _ => rfl⟩
  | step κ j =>
    simp only [inner, many, passed_none, Option.isSome_none, Bool.false_eq_true, if_false, lift_out h] at hr
    obtain ⟨a, -, hr⟩ := leaf_bind.1 hr
    rw [leaf_pure.1 hr]; exact ⟨rfl, fun _ _ => rfl⟩
  | message κ j m =>
    simp only [inner, many, passed_none, Option.isSome_none, Bool.false_eq_true, if_false] at hr
    cases hk : g.known κ with
    | none => rw [hk] at hr; rw [leaf_pure.1 hr]; exact ⟨rfl, fun _ _ => rfl⟩
    | some b' =>
      simp only [hk, Option.elim_some, lift_out h] at hr
      obtain ⟨_, -, hr⟩ := leaf_bind.1 hr
      obtain ⟨_, -, hr⟩ := leaf_bind.1 hr
      rw [leaf_pure.1 hr]; exact ⟨rfl, fun _ _ => rfl⟩

theorem passer_leaf {κ : ℕ} (x : Ask) (g : Many) (hg : g.order[i]? = some κ) (hx : aim x = some κ) (r : x.Reply × Many)
    (hr : Arith.Leaf (passer u i b x g) r) : r.2 = g := by
  have hm : κ ∈ g.order := List.mem_of_getElem? hg
  cases x with
  | hash x => cases hx
  | commit κ c l x => cases hx
  | omega κ' =>
    cases hx
    simp only [passer, many, passed_some, hm, not_true, if_false, if_pos hg] at hr
    rw [leaf_pure.1 hr]
  | tee κ' => simp only [passer, many] at hr; rw [leaf_pure.1 hr]
  | step κ' j =>
    cases hx
    simp only [passer, many, passed_some, if_pos hg, Option.isSome_some, if_true] at hr
    obtain ⟨a, -, rfl⟩ := leaf_map.1 hr; rfl
  | message κ' j m =>
    cases hx
    simp only [passer, many, passed_some, if_pos hg, Option.isSome_some, if_true] at hr
    obtain ⟨a, -, rfl⟩ := leaf_map.1 hr; rfl

theorem leaf_served {σ : Type} {H : (x : Call) → σ → Coin.P (x.Reply × σ)} {z : Coin.Prog Call Call.Reply α}
    {s : σ} {r : α × σ} (h : Arith.Leaf (z.serve H s) r) : Arith.Leaf z r.1 := by
  induction z generalizing s with
  | ret a => rw [leaf_pure.1 h]; exact .ret a
  | coin n k ih => obtain ⟨j, h⟩ := Base.leaf_coin.1 h; exact .coin j (ih j h)
  | ask x k ih => obtain ⟨a, -, h⟩ := leaf_bind.1 h; exact .ask a.1 (ih _ h)

theorem after_keeps {g : Many} {κ : ℕ} (hg : g.order[i]? = some κ) (x : Ask) : (after g x)[i]? = some κ := by
  cases x <;> simp only [after, hg]
  split_ifs
  · exact hg
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hg).1, hg]

def passed (tr : Bytes) (p : Coin.Prog Ask Ask.Reply α) (g : Many) (s : St) : Coin.P (α × Many) :=
  (fun r => (r.1.1, close i b r.1.2 r.2)) <$> (p.serve (passer u i b) g).serve (resp u b tr) s

theorem passed_ask (tr : Bytes) (x : Ask) (k : x.Reply → Coin.Prog Ask Ask.Reply α) (g : Many) (s : St) :
    passed u i b tr (.ask x k) g s =
      (passer u i b x g).serve (resp u b tr) s >>= fun r => passed u i b tr (k r.1.1) r.1.2 r.2 := by
  simp only [passed, serve_ask, serve_bind, map_bind]

theorem late (h : ∀ x, out (.hash x) = Coin.call x) {κ : ℕ} (p : Coin.Prog Ask Ask.Reply α) : ∀ (g : Many) (s : St),
    g.order[i]? = some κ → (s.set = fun _ => none) → EqvAt (pkEncode (b.key u).rho (b.key u).t) o
      (p.serve (inner u out) (merge b κ g s)) (passed u i b (take 64 o) p g s) := by
  induction p with
  | ret a => intro g s hg _; exact .of_eq (by simp only [passed, serve_ret, map_def, ret_bind, close, hg]; rfl)
  | coin n k ih => intro g s hg hs; exact EqvAt.bind_right (p := .coin n .ret) fun j _ => ih j g s hg hs
  | ask x k ih =>
    intro g s hg hs
    rw [passed_ask, serve_ask]
    by_cases hx : aim x = some κ
    · refine ((onKey u i b h s x g hg hx).bind_left _).trans ?_
      rw [bind_map_left]
      refine EqvAt.bind_right fun r hr => ih _ _ _ ?_ ((serve_set u b _ _ s r hr).trans hs)
      rw [passer_leaf u i b x g hg hx _ (leaf_served hr), hg]
    · rw [other u i b h _ hs x g fun κ' hk e => hx (by rw [after_keeps i hg] at e; cases e; exact hk), beside u b h κ s x g hx,
        bind_map_left, bind_map_left]
      refine EqvAt.bind_right fun r hr => ih _ _ _ ?_ hs
      rw [(inner_leaf u h x g r hr).1, after_keeps i hg]

theorem earlyR (h : ∀ x, out (.hash x) = Coin.call x) (p : Coin.Prog Ask Ask.Reply α) : ∀ g : Many, g.order.length ≤ i →
    (∀ κ ∉ g.order, g.blank κ = none) → Eqv (p.serve (inner u out) g) (draw >>= fun b =>
      Coin.call (pkEncode (b.key u).rho (b.key u).t) >>= fun o => passed u i b (take 64 o) p g (freshR u b)) := by
  induction p with
  | ret a =>
    intro g hl _
    have : g.order[i]? = none := List.getElem?_eq_none hl
    simp only [passed, serve_ret, map_def, ret_bind, close, this]
    exact ((Eqv.bind_right fun _ _ => Eqv.drop _ _).trans (Eqv.drop _ _)).symm
  | coin n k ih =>
    intro g hl hb
    refine (Eqv.bind_right (p := .coin n .ret) fun j _ => ih j g hl hb).trans ((Eqv.comm _ _ _).trans ?_)
    exact Eqv.bind_right fun b _ => Eqv.comm _ _ _
  | ask x k ih =>
    intro g hl hb
    simp only [passed_ask, serve_ask]
    by_cases hx : (after g x).length ≤ i
    · refine (Eqv.bind_right fun r hr => ih r.1 r.2 ?_ fun κ hk => ?_).trans ((Eqv.comm _ _ _).trans
        (Eqv.bind_right fun b _ => (Eqv.comm _ _ _).trans (Eqv.bind_right fun o _ => .of_eq ?_)))
      · rw [(inner_leaf u h x g r hr).1]; exact hx
      · obtain ⟨h1, h2⟩ := inner_leaf u h x g r hr
        rw [h1] at hk
        refine (h2 κ hk).trans (hb κ fun hm => hk ?_)
        cases x <;> simp only [after, hm]
        split_ifs <;> simp [hm]
      · rw [other u i b h _ rfl x g fun κ _ => by rw [List.getElem?_eq_none hx]; simp, bind_map_left]
    · obtain ⟨κ, rfl, hn⟩ : ∃ κ, x = .omega κ ∧ κ ∉ g.order := by
        cases x with
        | omega κ => exact ⟨κ, rfl, fun hm => hx (by simpa [after, hm] using hl)⟩
        | _ => exact absurd hl hx
      have hi : (g.order ++ [κ])[i]? = some κ := by
        have : i = g.order.length := by
          simp only [after, hn, not_false_iff, if_true, List.length_append, List.length_singleton] at hx; omega
        simp [this]
      simp only [inner, passer, many, passed_none, passed_some, hn, not_false_iff, if_true, hi, lift_out h]
      rw [get_noneR (g := { g with order := g.order ++ [κ] }) (hb κ hn)]
      simp only [bind_assoc, pure_bind]
      refine Eqv.bind_right fun b _ => (Eqv.drop (Coin.call (pkEncode (b.key u).rho (b.key u).t)) _).symm.trans
        (EqvAt.after fun o => ?_)
      exact late u i b h (k b.ω) { g with order := g.order ++ [κ] } (freshR u b) hi rfl
end Gyre.Async.Game.Level
