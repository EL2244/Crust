import SpongeKem.CastWalk
/-! Streams, tags, the dispute and the layer. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX
variable {K : Kem1} {Z : Alt K} {α β : Type}
attribute [local irreducible] form stored

theorem tp_then {T : BP K α} {T'} {k : α → BP K β} {k'} (h : tp Z T = T') (hk : ∀ x, tp Z (k x) = k' x) : tp Z (T.bind k) = T'.bind k' := by
  rw [tp_bind, h]; exact congrArg _ (funext hk)
theorem tp_to {T : BP K α} {T'} (f : α → β) (h : tp Z T = T') : tp Z (T.map f) = T'.map f := by rw [tp_map, h]
theorem tp_ite {c : Prop} {i i' : Decidable c} {a b : BP K α} {a' b'} (h1 : tp Z a = a') (h2 : tp Z b = b') :
    tp Z (@ite _ c i a b) = @ite _ c i' a' b' := by
  by_cases e : c
  · rw [if_pos e, if_pos e, h1]
  · rw [if_neg e, if_neg e, h2]
theorem Like.ret' {f : α → β} {x : α} {y : β} (e : y = f x) : Like Z f (.ret x) (.ret y) := e ▸ Like.ret x
theorem tp_fetch (R i rid pk rk) : tp Z (fetch R i rid pk rk) = fetch R i rid pk rk := by
  have one : ∀ (m : Bool) (c : Nat × Lab × Id × Id), tp Z (getBig (K := K)
      (.eval c.1 (if c.2.1 = .late then .late rid c.2.2.1 c.2.2.2 m else .strm c.2.1 c.2.2.1 c.2.2.2 m))) = getBig (K := Z.kem)
      (.eval c.1 (if c.2.1 = .late then .late rid c.2.2.1 c.2.2.2 m else .strm c.2.1 c.2.2.1 c.2.2.2 m)) := fun m c => by
    rw [tp_getBig]; split <;> rfl
  exact tp_then (tp_each (one false) _) fun _ => tp_to _ (tp_each (one true) _)
theorem tp_mkTags (pk i th l) : tp Z (mkTags pk i th l) = mkTags pk i th l := tp_each (fun _ => tp_to _ (tp_getBig _)) _
theorem tp_checks (pk i th nm snd e tags) : tp Z (checks pk i th nm snd e tags) = checks pk i th nm snd e tags :=
  tp_to _ (tp_each (fun _ => tp_getBit _) _)

theorem tp_runHash (k rid a b) : tp Z (runHash k rid a b) = runHash k rid a b := tp_then (tp_getH _) fun _ => tp_getBig _
theorem tp_agrees (k st) : tp Z (agrees k st) = agrees k st := by
  unfold agrees; split
  · exact tp_then (tp_getH _) fun _ => tp_to _ (tp_getBig _)
  · exact tp_getBit _
  · exact tp_to _ (tp_runHash ..)
  · exact tp_to _ (tp_getBig _)
theorem tp_printed (k st) : tp Z (printed k st) = printed k st := tp_to _ (tp_runHash ..)
theorem tp_ticketed (k st tk) : tp Z (ticketed k st tk) = ticketed k st tk := by
  unfold ticketed; split
  · exact tp_getBit _
  · rfl
theorem tp_notes (pk cx me who G) : tp Z (notes pk cx me who G) = notes pk cx me who G := tp_each (fun _ => tp_to _ (tp_getBig _)) _
theorem tp_vouched (pk f cx me i G slots) : tp Z (vouched pk f cx me i G slots) = vouched pk f cx me i G slots :=
  tp_to _ (tp_each (fun _ => tp_getBit _) _)
theorem like_told (k) : Like Z (tAns Z) (told k) (told k) := congrArg (Prog.ask _) (funext fun a => by cases a <;> rfl)
theorem like_hearOn (c d me name pk x) : Like Z (tAns Z) (hearOn agrees c d me name pk x) (hearOn agrees c d me name pk x) := by
  have q : Like Z (tAns Z) (.ret .quiet) (.ret .quiet) := .ret _
  cases x with
  | row =>
    exact .bind (tp_each (fun _ => tp_to _ (tp_runHash ..)) _) fun _ => .bind (tp_hashP _) fun _ => .bind (tp_hashP _) fun _ =>
      .map (tp_notes ..) fun _ => rfl
  | accuse st tk =>
    exact .ite (fun _ => q) fun _ => .bind (tp_ticketed ..) fun _ => .ite (fun _ => q) fun _ => .bind (tp_agrees ..) fun _ =>
      .ite (fun _ => q) fun _ => .bind (tp_printed ..) fun _ => .ite (fun _ => q) fun _ => .bind (tp_hashP _) fun _ => .bind (tp_hashP _) fun _ =>
        .map (tp_notes ..) fun _ => rfl
  | witness i j dg t =>
    exact .ite (fun _ => q) fun _ => .bind (tp_hashP _) fun _ => .bind (tp_getBit _) fun _ => .ite (fun _ => .ret _) fun _ =>
      .map (tp_notes ..) fun _ => rfl
  | «show» st slots =>
    exact .ite (fun _ => q) fun _ => .bind (tp_hashP _) fun _ => .bind (tp_hashP _) fun _ => .bind (tp_vouched ..) fun _ =>
      .ite (fun _ => q) fun _ => .bind (tp_printed ..) fun _ => .ite (fun _ => q) fun _ => .bind (tp_agrees ..) fun _ =>
        .ite (fun _ => q) fun _ => like_told _
  | held i dg slots => exact .ite (fun _ => q) fun _ => .bind (tp_hashP _) fun _ => .map (tp_vouched ..) fun _ => rfl
theorem like_rhear (U) (s : RWorld K) (p name x) : Like Z (tAns Z) (rhear U s p name x) (rhear U (tW Z s) p name x) := by
  unfold rhear rhearBy
  rw [show (tW Z s).disk = s.disk from rfl]
  split
  · exact .ite (fun _ => like_hearOn ..) fun _ => .ret _
  · exact .ret _

variable (U : Setup) (cap : Caps) (E : Env) (s : RWorld K) (h : Nat) (P : RProc K)
theorem like_still : LikeR Z (still s) (still (tW Z s)) := .ret _
theorem like_put : LikeR Z (still (s.put h P)) (still ((tW Z s).put h (tP Z P))) := tW_put (Z := Z) s h P ▸ like_still _
theorem like_rrefuse (j) : LikeR Z (rrefuse s h P j) (rrefuse (tW Z s) h (tP Z P) j) := by
  refine Like.ret' (Prod.ext ?_ (tW_put s h { P with dead := true }).symm)
  cases j with
  | none => rfl
  | some j => show (if P.hd.kind = .batch then _ else _) = tAns Z (if P.hd.kind = .batch then _ else _); split <;> rfl
theorem like_ronOk (v) {k k'} (hk : ∀ e, LikeR Z (k e) (k' e)) : LikeR Z (ronOk s h P v k) (ronOk (tW Z s) h (tP Z P) v k') := by
  cases v with
  | drop => exact like_rrefuse s h P none
  | complain j => exact like_rrefuse s h P (some j)
  | ok e => exact hk e
theorem tp_tagsFor (th nm x) : tp Z (tagsFor U P th nm x) = tagsFor U (tP Z P) th nm x := tp_mkTags ..
theorem tp_tagHashes (y w G) : tp Z (tagHashes P y w G) = tagHashes (tP Z P) y w G :=
  tp_each (fun _ => tp_then (tp_getH _) fun _ => tp_to _ (tp_getBig _)) _
theorem tp_wrap (y w G m hs) : tp Z (RO.wrap P y w G m hs) = RO.wrap (tP Z P) y w G m hs :=
  tp_then (tp_each (fun _ => tp_to _ (tp_getBig _)) _) fun _ => tp_then (tp_getH _) fun _ => tp_to _ (tp_getBytes _)
theorem like_emit (rid m hs) : LikeR Z (emit U s h P rid m hs) (emit U (tW Z s) h (tP Z P) rid m hs) :=
  .bind (tp_tagHashes ..) fun _ => .map (tp_wrap ..) fun r => Prod.ext rfl
    (tW_put { s with log := .tagged P.hd rid P.i (P.round + 1) P.th :: s.log } h { P with sk := r.2.1, round := P.round + 1 }).symm
theorem like_receive (x sum rc) {k k'} (hk : ∀ c th, LikeR Z (k c th) (k' c th)) :
    LikeR Z (receive U s h P x sum rc k) (receive U (tW Z s) h (tP Z P) x sum rc k') :=
  .bind (tp_getBig _) fun _ => .bind (tp_ite rfl (tp_getBit _)) fun _ => .ite (fun _ => like_rrefuse ..) fun _ => .bind (tp_hashP _) fun _ => hk _ _
theorem like_rfin (rid) : LikeR Z (rfin U s h P rid) (rfin U (tW Z s) h (tP Z P) rid) :=
  .ite (fun _ => like_still _) fun _ => .bind (tp_tagHashes ..) fun _ => .map (tp_wrap ..) fun _ => Prod.ext rfl
    (tW_put { s with log := .failed P.hd rid P.i :: s.log } h { P with dead := true }).symm
theorem like_rhanded (tags) : LikeR Z (rhanded U s h P tags) (rhanded U (tW Z s) h (tP Z P) tags) :=
  .ite (fun _ => like_still _) fun _ => .bind (tp_each (fun _ => tp_getBit _) _) fun _ => like_rrefuse ..
theorem like_echoIn (th nm sent len x) {k k'} (hk : ∀ e, LikeR Z (k e) (k' e)) :
    LikeR Z (echoIn U s h P th nm sent len x k) (echoIn U (tW Z s) h (tP Z P) th nm sent len x k') :=
  .bind (tp_checks ..) fun _ => .ite (fun _ => like_rrefuse ..) fun _ => like_ronOk s h P _ hk
theorem like_spreadIn (th nm sent x) {k k'} (hk : ∀ e, LikeR Z (k e) (k' e)) :
    LikeR Z (spreadIn U s h P th nm sent x k) (spreadIn U (tW Z s) h (tP Z P) th nm sent x k') :=
  .bind (tp_checks ..) fun _ => .ite (fun _ => like_rrefuse ..) fun _ => like_ronOk s h P _ hk
theorem like_rwrite (rid k d) : LikeR Z (rwrite U s h P rid k d) (rwrite U (tW Z s) h (tP Z P) rid k d) :=
  .bind (tp_tagsFor ..) fun _ => like_emit U _ h { P with sent := .nil, key := some k } ..
theorem like_rpassed (rid cs first) : LikeR Z (rpassed U cap E s h P rid cs first) (rpassed U cap E (tW Z s) h (tP Z P) rid cs first) := by
  unfold rpassed
  rw [show (tP Z P).hd = P.hd from rfl]
  split
  · exact .ite (fun _ => .fail) fun _ => like_emit U _ h { P with sent := first } ..
  · exact .ite (fun _ => .fail) fun _ => .bind (tp_tagsFor ..) fun _ => like_emit U _ h { P with sent := _ } ..
  · split
    · exact like_rwrite ..
    · exact .fail
theorem like_rlast (x sum rc) : LikeR Z (rlast U s h P x sum rc) (rlast U (tW Z s) h (tP Z P) x sum rc) := by
  refine like_receive U s h P x sum rc fun _ _ => like_echoIn U s h P _ _ _ _ x fun _ => ?_
  rw [show (tP Z P).key = P.key from rfl]
  split
  · exact Like.ret' (Prod.ext rfl (tW_put { s with marks := (P.p, P.th) :: s.marks } h { P with dead := true }).symm)
  · exact .fail

end E2E.AO
