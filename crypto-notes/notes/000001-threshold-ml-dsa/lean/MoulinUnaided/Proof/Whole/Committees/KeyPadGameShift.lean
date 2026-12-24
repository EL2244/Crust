import MoulinUnaided.Proof.Whole.Channels.KeyPadGameBase
import MoulinUnaided.Proof.Whole.Committees.KeyEarlyBase
open _root_.Common Common.Coin Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {β γ : Type}

abbrev Shifts (G : Setup) (T : Kinds) := Known G T → T.Sid → Party G → Party G → Dealt
def shift (sh : Shifts G T) (F : Table N T) : Table N T
  | .named k (.encryption r i j) => (F (.named k (.encryption r i j))).map (· - sh k r i j)
  | y => F y
def shifted (sh : Shifts G T) (w : Ground B N) : Ground B N := (w.1, w.2.1, shift sh w.2.2)
def Ora.Seals : Ora N T → Prop | .named _ (.encryption ..) => True | _ => False
variable {sh sh' : Shifts G T} {F : Table N T}
theorem shift_other {y : Ora N T} (hy : ¬ y.Seals) : shift sh F y = F y := by
  rcases y with _ | _ | ⟨k, x⟩ <;> try rfl
  cases x <;> first | rfl | exact (hy trivial).elim
theorem shift_seal (k r i j) : shift sh F (.named k (.encryption r i j)) = (F (.named k (.encryption r i j))).map (· - sh k r i j) := rfl
theorem seals_cases (y : Ora N T) : ¬ y.Seals ∨ ∃ k r i j, y = .named k (.encryption r i j) := by
  rcases y with _ | _ | ⟨k, x⟩ <;> try exact .inl id
  cases x <;> first | exact .inl id | exact .inr ⟨_, _, _, _, rfl⟩
theorem shift_update {y : Ora N T} (hy : ¬ y.Seals) (v : Option y.Reply) :
    shift sh (Function.update F y v) = Function.update (shift sh F) y v := by
  funext y'
  by_cases e : y' = y
  · subst e; rw [shift_other hy, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne e]
    obtain h | ⟨k, r, i, j, rfl⟩ := seals_cases y'
    · rw [shift_other h, shift_other h, Function.update_of_ne e]
    · rw [shift_seal, shift_seal, Function.update_of_ne e]
theorem shift_update_seal (k r i j) (u : Dealt) : shift sh (Function.update F (.named k (.encryption r i j)) (some u)) =
    Function.update (shift sh F) (.named k (.encryption r i j)) (some (u - sh k r i j)) := by
  funext y'
  by_cases e : y' = .named k (.encryption r i j)
  · subst e; rw [shift_seal, Function.update_self, Function.update_self]; rfl
  · rw [Function.update_of_ne e]
    obtain h | ⟨k, r, i, j, rfl⟩ := seals_cases y'
    · rw [shift_other h, shift_other h, Function.update_of_ne e]
    · rw [shift_seal, shift_seal, Function.update_of_ne e]
theorem shift_congr (h : ∀ k r i j, (F (.named k (.encryption r i j))).isSome → sh k r i j = sh' k r i j) :
    shift sh F = shift sh' F := by
  funext y
  obtain hy | ⟨k, r, i, j, rfl⟩ := seals_cases y
  · rw [shift_other hy, shift_other hy]
  · rw [shift_seal, shift_seal]
    cases e : F (.named k (.encryption r i j)) with
    | none => rfl
    | some u => rw [h k r i j (by rw [e]; rfl)]

theorem serve_call {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (x : Q) (s : σ) :
    (Coin.call x : Coin.Prog Q R _).serve h s = h x s := bind_pure (h x s)

variable (K : Kem) (sk : Host N → Bytes) (sh)
def Comm (q : Asking N T β) : Prop := ∀ F, q.serve (Q' := Ask) (R' := Ask.Reply) (random K sk) (shift sh F) =
  (fun r => (r.1, shift sh r.2)) <$> q.serve (random K sk) F
variable {K sk sh} {f : Prf G T} {tab : Slot N → Bytes}
theorem Comm.pure (b : β) : Comm sh K sk (Pure.pure b : Asking N T β) := fun _ => rfl
theorem Comm.bind {q : Asking N T β} {k : β → Asking N T γ} (hq : Comm sh K sk q) (hk : ∀ b, Comm sh K sk (k b)) :
    Comm sh K sk (q >>= k) := fun F => by
  rw [serve_bind, serve_bind, hq, bind_map_left, _root_.map_bind]
  exact bind_congr fun r => hk _ _
theorem Comm.map {q : Asking N T β} (k : β → γ) (hq : Comm sh K sk q) : Comm sh K sk (k <$> q) :=
  hq.bind fun _ => .pure _
theorem Comm.call {y : Ora N T} (hy : ¬ y.Seals) : Comm sh K sk (Coin.call y : Asking N T _) := fun F => by
  have e (F : Table N T) : (Coin.call y : Asking N T _).serve (Q' := Ask) (R' := Ask.Reply) (random K sk) F =
      random K sk y F := serve_call _ _ _
  have l : lazily (Q' := Ask) (R := Ask.Reply) y (shift sh F) = (fun r => (r.1, shift sh r.2)) <$> lazily y F := by
    unfold lazily
    rw [shift_other hy]
    cases F y with
    | some v => rfl
    | none => simp only [Functor.map_map, shift_update hy]
  rw [e, e]
  cases y with
  | dec a c => rfl
  | table s x => exact l
  | named k x => exact l
theorem comm_opened (a c x) : Comm sh K sk (opened f 3 tab a c x) := by
  unfold opened
  split_ifs
  · exact .call id
  · exact .map _ (.call id)
theorem comm_value (v : Vault N T) (h : ℕ) {x : Input G T} (hx : ∀ r i j, x ≠ .encryption r i j) : Comm sh K sk (v.value f h x) := by
  unfold Vault.value
  cases v.key h with
  | inl b => exact .pure _
  | inr k => exact Comm.call (y := .named k x) fun hs => by cases x <;> first | exact hs | exact hx _ _ _ rfl
def Low.Plain : Low B N → Prop | .sealed .. | .svc (.eval _ (.encryption ..)) => False | _ => True
theorem comm_vault {y : Svc N T} (hy : (Low.svc (B := B) y).Plain) (v : Vault N T) : Comm sh K sk (vault f 3 tab y v) := by
  cases y with
  | pair s label ct =>
    simp only [vault, show (2 : ℕ) ≤ 3 by omega, if_true]; split
    · split_ifs <;> exact .pure _
    · exact .pure _
  | pairC j i own label ct =>
    simp only [vault]; split
    exacts [(comm_opened _ _ _).bind fun _ => .pure _, .pure _]
  | outside a ct y => exact .map _ (comm_opened _ _ _)
  | eval h x => exact .map _ (comm_value v h fun r i j e => by subst e; exact hy)
  | test h e t => simp only [vault]; split_ifs; exacts [.pure _, .map _ (comm_value v h fun _ _ _ e => nomatch e)]
  | _ => exact .pure _

variable (H : Bytes → Out) (g : Ghost B.sight) (K f sk tab sh)
abbrev Two (p : Lay B N β) (w : Ground B N) (P : β → Ground B N → Prop) : Prop :=
  Both H (server K f sk tab true) (server K f sk tab false) (fun w => g.lost w.1.2) p p (shifted sh w) w
    fun a t t' => t = shifted sh t' ∧ P a t'
variable {H g K f sk tab sh} {w : Ground B N}
theorem stays (hL : Lawful' H g) (seals : Bool) : Stays H (server (B := B) K f sk tab seals) fun w => g.lost w.1.2 :=
  fun x w hw r hr => lost_stays hL (Coin.call x) hw r (by
    have e : (Coin.call x : Lay B N _).serve (server K f sk tab seals) w = server K f sk tab seals x w := serve_call _ _ _
    rw [e]; exact hr)
theorem two_call {y : Low B N} (hy : y.Plain) {P : y.Reply → Ground B N → Prop}
    (hP : OnGround H K f sk tab false (Coin.call y) w fun a w' => g.lost w'.1.2 ∨ P a w') : Two sh K sk f tab H g (Coin.call y) w P := by
  have e (s) (w : Ground B N) : (Coin.call y : Lay B N _).serve (server K f sk tab s) w = server K f sk tab s y w := serve_call _ _ _
  have c : server K f sk tab true y (shifted sh w) = (fun r => (r.1, shifted sh r.2)) <$> server K f sk tab false y w := by
    obtain ⟨z, v, F⟩ := w
    cases y with
    | sealed => exact hy.elim
    | svc y => simp only [server, shifted, comm_vault hy v F, Functor.map_map]
    | logged | refit => rfl
    | _ => simp only [server, shifted, Functor.map_map]
  refine Both.support (P := fun _ t t' => t = shifted sh t') ?_ hP
  unfold Both
  rw [e, e, c, lawM_map]
  exact (Couple.of_map _ rfl).mono fun r _ r' _ hr => by rw [hr]; exact ⟨rfl, rfl⟩
theorem both_stream {h k r i j} (hk : w.2.1.key h = .inr k) :
    distM H ((svc (.eval h (.encryption r i j)) : Lay B N _).serve (server K f sk tab true) (shifted sh w)) =
      (distM H ((svc (.eval h (.encryption r i j)) : Lay B N _).serve (server K f sk tab false) w)).map
        fun o => (o.1 - sh k r i j, shifted sh o.2) := by
  obtain ⟨z, v, F⟩ := w
  have e (s) (w : Ground B N) : (svc (.eval h (.encryption r i j)) : Lay B N _).serve (server K f sk tab s) w =
      server K f sk tab s (.svc (.eval h (.encryption r i j))) w := serve_call _ _ _
  have e' (F : Table N T) : (Coin.call (Ora.named k (.encryption r i j)) : Asking N T _).serve (Q' := Ask) (R' := Ask.Reply)
      (random K sk) F = lazily (Ora.named k (.encryption r i j)) F := serve_call _ _ _
  simp only [e, server, shifted, vault, Vault.value, show v.key h = .inr k from hk, Sum.elim_inr, serve_map, e',
    Functor.map_map, lawM_map, PMF.map_comp]
  unfold lazily
  rw [shift_seal]
  cases F (.named k (.encryption r i j)) with
  | some u => simp only [Option.map_some, lawM_pure, PMF.pure_map]; rfl
  | none =>
    simp only [Option.map_none, lawM_map, lawM_unif, PMF.map_comp]
    refine ext_mean fun p => ?_
    rw [mean_map, mean_map]
    refine (mean_flat_add (α := Dealt) (-sh k r i j) _).symm.trans (mean_congr _ fun u _ => ?_)
    simp only [Function.comp]
    rw [shift_update_seal, sub_eq_add_neg]
end MoulinUnaided.Whole.Pairwise.OnHosts
