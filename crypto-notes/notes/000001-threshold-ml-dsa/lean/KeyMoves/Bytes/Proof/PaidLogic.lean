import KeyMoves.Bytes.Statement.Solvers
import Common.Tools.Calls

/-! # Each signature of honest code follows a call of the hash -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β : Type}

def Call.isSign : Call F → Bool | .sign .. => true | _ => false
/-- A bound on the calls of oracles bounds the signatures. -/
def Covered (p : Prog (Call F) Call.Ans α) : Prop := ∀ n, p.Calls Call.isOracle n → p.Calls Call.isSign n
/-- The program keeps this property of what follows it. -/
structure Funded (p : Prog (Call F) Call.Ans α) : Prop where
  out : ∀ (β : Type) (k : α → Prog (Call F) Call.Ans β), (∀ a, Covered (k a)) → Covered (p >>= k)
theorem Funded.pure (a : α) : Funded (pure a : Prog (Call F) Call.Ans α) := ⟨fun _ _ h => h a⟩
theorem Funded.bind {p : Prog (Call F) Call.Ans α} {f : α → Prog (Call F) Call.Ans β} (h : Funded p) (g : ∀ a, Funded (f a)) : Funded (p >>= f) :=
  ⟨fun _ k hk => by rw [bind_assoc]; exact h.out _ _ fun a => (g a).out _ k hk⟩
theorem Funded.map {p : Prog (Call F) Call.Ans α} (f : α → β) (h : Funded p) : Funded (f <$> p) := by rw [← bind_pure_comp]; exact h.bind fun _ => .pure _
theorem Funded.call {c : Call F} (h : c.isSign = false) : Funded (call c : Prog (Call F) Call.Ans c.Ans) := ⟨fun _ _ hk n e =>
  ⟨by simp [h], fun r => (hk r _ (e.2 r)).mono (by simp [h])⟩⟩
theorem Funded.covered {p : Prog (Call F) Call.Ans α} (h : Funded p) : Covered p := by simpa using h.out _ Pure.pure fun _ _ _ => trivial
theorem Funded.serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Prog (Call F) Call.Ans (R x × σ)} (hh : ∀ x s, Funded (h x s)) (A : Prog Q R α) (s : σ) :
    Funded (A.serve h s) := by
  induction A generalizing s with
  | ret a => exact .pure _
  | draw l k ih => exact ⟨fun _ f hf n e b => (ih b s).out _ f hf n (e b)⟩
  | ask x k ih => exact (hh x s).bind fun r => ih ..

def Paid (c : Code F α) : Prop := Funded c.run
theorem paid_pure (a : α) : Paid (pure a : Code F α) := Funded.pure _
theorem Paid.failure : Paid (failure : Code F α) := Funded.pure _
theorem Paid.seq {c : Code F α} {f : α → Code F β} (h : Paid c) (g : ∀ a, Paid (f a)) : Paid (c >>= f) :=
  Funded.bind h fun | none => .pure _ | some a => g a
theorem paid_map {g : α → β} {c : Code F α} (h : Paid c) : Paid (g <$> c) := by rw [← bind_pure_comp]; exact h.seq fun _ => paid_pure _
theorem paid_guard (p : Prop) [Decidable p] : Paid (guard p : Code F Unit) := by
  unfold guard; split
  exacts [paid_pure _, .failure]
theorem paid_need (x : Option α) : Paid (need x : Code F α) := Funded.pure _
theorem paid_ask {c : Call F} (h : c.isSign = false) : Paid (ask c) := (Funded.call h).bind fun _ => .pure _
theorem Paid.orElse {c d : Code F α} (h : Paid c) (h' : Paid d) : Paid (c <|> d) := Funded.bind h fun | none => h' | some _ => .pure _
theorem Paid.ite (p : Prop) [Decidable p] {c d : Code F α} (h : Paid c) (h' : Paid d) : Paid (if p then c else d) := by split <;> assumption
theorem paid_mapM {X : Type} {g : X → Code F α} (l : List X) (h : ∀ x, Paid (g x)) : Paid (l.mapM g) := by
  induction l with
  | nil => exact paid_pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).seq fun _ => ih.seq fun _ => paid_pure _
theorem paid_all {X : Type} {g : X → Code F Bool} (l : List X) (h : ∀ x, Paid (g x)) : Paid (all l g) := by
  unfold all
  induction l with
  | nil => exact paid_pure _
  | cons a l ih => exact .seq (.seq (h a) fun _ => paid_guard _) fun _ => ih
theorem paid_val (z) : Paid (F := F) (ask (.val z)) := paid_ask rfl
theorem paid_str (o) : Paid (F := F) (str o) := paid_map (paid_ask rfl)
theorem paid_hash (w) : Paid (F := F) (hash w) := paid_str _
theorem paid_sign (p w) : Paid (F := F) (sign p w) := ⟨fun _ _ hk _ e =>
  ⟨Nat.zero_le _, fun d => ⟨e.1, fun σ => hk _ _ ((e.2 d).2 σ)⟩⟩⟩
theorem paid_prf (k w) : Paid (F := F) (prf k w) := .seq (paid_hash _) fun _ => paid_map (paid_str _)
theorem paid_nonce (p n) : Paid (F := F) (nonce p n) := paid_map (paid_map (paid_str _))
theorem paid_halves (s v nc i j ct) : Paid (F := F) (halves s v nc i j ct) := .seq (paid_prf ..) fun _ => .seq (paid_prf ..) fun _ => paid_pure _
theorem paid_sentLeaf (v nc a) : Paid (F := F) (sentLeaf v nc a) := .seq (paid_str _) fun _ => .seq (paid_str _) fun _ => paid_pure _
theorem paid_decaps (p c) : Paid (F := F) (decaps p c) := by
  unfold decaps; split
  exacts [paid_map (paid_ask rfl), .failure]
theorem paid_encaps (P p own K j n) : Paid (F := F) (encaps P p own K j n) := by
  refine .seq (paid_guard _) fun _ => ?_
  dsimp only; split
  exacts [.seq (paid_ask rfl) fun _ => paid_pure _, .seq (paid_map (paid_ask rfl)) fun _ => paid_pure _]
theorem paid_coins (P p own K j n) : Paid (F := F) (coins P p own K j n) := by
  unfold coins; split
  exacts [paid_ask rfl, paid_map (paid_ask rfl)]
theorem paid_signed (ev K j w) : Paid (F := F) (signed ev K j w) := .seq (paid_need _) fun _ => .seq (paid_hash _) fun _ => paid_ask rfl
theorem paid_value (k w) : Paid (F := F) (value k w) := .seq (paid_hash _) fun _ => paid_val _
theorem paid_mac (k w) : Paid (F := F) (mac k w) := .seq (paid_hash _) fun _ => paid_str _
theorem paid_cover (k ks) : Paid (F := F) (cover k ks) := paid_mapM _ fun _ => paid_map (paid_str _)
theorem paid_tagged (ev k w) : Paid (F := F) (tagged ev k w) := .seq (paid_hash _) fun _ => .seq (paid_mac ..) fun _ => paid_pure _
theorem paid_fresh (u p n) : Paid (F := F) (fresh u p n) := paid_map (paid_str _)
theorem paid_saltOf (p rid K u) : Paid (F := F) (saltOf p rid K u) := .seq (paid_fresh ..) fun _ => paid_prf ..
theorem paid_runKey (r l) : Paid (F := F) (runKey r l) := by
  unfold runKey; split
  exacts [.seq (paid_prf ..) fun _ => .seq (paid_prf ..) fun _ => paid_pure _, paid_pure _]
theorem paid_tags (r s x) : Paid (F := F) (tags r s x) := paid_mapM _ fun _ => paid_mac ..
theorem paid_hears (ev r s l x) : Paid (F := F) (hears ev r s l x) := .seq (paid_need _) fun _ => .seq (paid_need _) fun _ => paid_tagged ..
theorem paid_kappa (r l) : Paid (F := F) (kappa r l) := .seq (paid_runKey ..) fun _ => paid_prf ..
theorem paid_pairKey (r l) : Paid (F := F) (pairKey r l) := .seq (paid_runKey ..) fun _ => paid_prf ..
theorem paid_stream (r l g x) : Paid (F := F) (stream r l g x) := .seq (paid_kappa ..) fun _ => paid_prf ..
theorem paid_nodeKey (r y came m W) : Paid (F := F) (nodeKey r y came m W) := by
  induction m generalizing W with
  | zero => exact paid_pure _
  | succ m ih =>
    unfold nodeKey; split; · exact paid_pure _
    split
    exacts [.seq (ih _) fun _ => paid_prf .., .seq (paid_kappa ..) fun _ => paid_prf ..]
theorem paid_entry (r y l) : Paid (F := F) (entry r y l) :=
  .seq (paid_mapM _ fun _ => paid_map (paid_str _)) fun _ => .seq (paid_pairKey ..) fun _ => .seq (paid_str _) fun _ => .seq (paid_hash _) fun _ => paid_pure _
theorem paid_suOf (K kind L heard list) : Paid (F := F) (suOf K kind L heard list) := .seq (paid_hash _) fun _ => paid_hash _
theorem paid_kid (b g) : Paid (F := F) (kid b g) := .seq (paid_suOf ..) fun _ => paid_hash _
theorem paid_seat (st p) : Paid (F := F) (seat st p) := .seq (paid_guard _) fun _ => paid_need _
theorem paid_member (st p) : Paid (F := F) (member st p) := .seq (paid_seat ..) fun _ => .seq (paid_need _) fun _ => paid_pure _
theorem paid_admitted (st p su) : Paid (F := F) (admitted st p su) :=
  .seq (paid_seat ..) fun _ => .seq (paid_need _) fun _ => .seq (paid_guard _) fun _ => paid_pure _
theorem paid_seedAt (st p su U) : Paid (F := F) (seedAt st p su U) := .seq (paid_admitted ..) fun _ => .seq (paid_guard _) fun _ => paid_pure _
theorem paid_dealt (R s f f' l) : Paid (F := F) (dealt R s f f' l) := by
  unfold dealt; dsimp only; split
  · exact .seq (paid_mapM _ fun _ => paid_map (paid_mapM _ fun _ => paid_map (paid_value ..))) fun _ => paid_pure _
  · exact .seq (paid_map (paid_value ..)) fun _ => .seq (paid_mapM _ fun _ => paid_map (paid_value ..)) fun _ =>
      .seq (paid_mapM _ fun _ => paid_map (paid_value ..)) fun _ => paid_pure _
theorem paid_pads (r l i j c) : Paid (F := F) (pads r l i j c) :=
  .seq (paid_runKey ..) fun _ => .seq (paid_mapM _ fun _ => paid_map (paid_value ..)) fun _ => .seq (paid_value ..) fun _ => paid_pure _
theorem paid_seedHash (p n me) : Paid (F := F) (seedHash p n me) := .seq (paid_fresh ..) fun _ => .seq (paid_nonce ..) fun _ => paid_map (paid_str _)
theorem paid_sealOf (s c) : Paid (F := F) (sealOf s c) := paid_map (paid_str _)
theorem paid_meets (s j u salt c) : Paid (F := F) (meets s j u salt c) := .seq (paid_sealOf ..) fun _ => paid_pure _
theorem paid_passing (st p s X Q) : Paid (F := F) (passing st p s X Q) :=
  .seq (paid_member ..) fun _ => .seq (paid_hash _) fun _ => .seq (paid_guard _) fun _ => .seq (paid_all _ fun _ => .seq (paid_need _) fun c =>
    .seq (by cases c.2; exacts [paid_pure _, paid_meets ..]) fun _ => .seq (paid_saltOf ..) fun _ => .seq (paid_meets ..) fun _ => paid_pure _) fun _ => paid_pure _
theorem paid_drawn {M : Type} [AddCommGroup M] [Module T.A M] (s R su y j use) (part : Val (On T) → M) : Paid (F := F) (drawn s R su y j use part) :=
  paid_map (paid_mapM _ fun _ => paid_map (paid_value ..))
theorem paid_padding {M : Type} [AddCommGroup M] (s su Z j use) (part : Val (On T) → M) : Paid (F := F) (padding s su Z j use part) :=
  paid_map (paid_mapM _ fun _ => paid_map (paid_value ..))
theorem paid_barePoint (st p R su) : Paid (F := F) (barePoint st p R su) :=
  .seq (paid_admitted ..) fun _ => .seq (paid_need _) fun _ => .seq (paid_guard _) fun _ => paid_map (paid_drawn ..)

theorem paid_run (st p n s) : Paid (F := F) (run st p n s) := .seq (paid_seat ..) fun _ => .seq (paid_need _) fun _ => .seq (paid_guard _) fun _ => paid_pure _
theorem paid_rowsRun (st p n s) : Paid (F := F) (rowsRun st p n s) := .seq (paid_run ..) fun _ => by
  split
  exacts [paid_pure _, .failure]
theorem paid_setupRun (st p n s) : Paid (F := F) (setupRun st p n s) := .seq (paid_run ..) fun _ => by
  split
  exacts [paid_pure _, .failure]
theorem paid_keepRow (st p K j row s) : Paid (F := F) (keepRow st p K j row s) := .seq (paid_hash _) fun _ => .seq (paid_guard _) fun _ => paid_pure _
theorem paid_hold (st ev p K kid Q w) : Paid (F := F) (hold st ev p K kid Q w) := .seq (paid_all _ fun _ => paid_signed ..) fun _ => paid_pure _

end KeyMoves.Bytes
