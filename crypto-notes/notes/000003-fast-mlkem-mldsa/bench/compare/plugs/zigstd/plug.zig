// C ABI (pq.h) over Zig's standard library: ML-KEM, ML-DSA.
const std = @import("std");
const crypto = std.crypto;
const B = [*]const u8;
const O = [*]u8;
const al = std.heap.c_allocator;

fn new(comptime T: type) *T {
    return al.create(T) catch unreachable;
}
fn ex(comptime f: anytype, comptime n: []const u8) void {
    @export(f, .{ .name = n });
}

fn Dsa(comptime M: type, comptime n: []const u8) type {
    return struct {
        const KP = @typeInfo(@TypeOf(M.newKeyFromSeed)).@"fn".return_type.?;
        const pkl = M.PublicKey.encoded_length;
        const skl = M.SecretKey.encoded_length;
        const sgl = M.Signature.encoded_length;
        fn keygen(s: *const [32]u8, pk: O, sk: O) callconv(.c) c_int {
            const k = M.newKeyFromSeed(s);
            pk[0..pkl].* = k.pk.toBytes();
            sk[0..skl].* = k.sk.toBytes();
            return 1;
        }
        fn fromseed(s: *const [32]u8) callconv(.c) *KP {
            const h = new(KP);
            h.* = M.newKeyFromSeed(s);
            return h;
        }
        fn import(sk: B, l: usize) callconv(.c) ?*KP {
            if (l != skl) return null;
            const h = new(KP);
            h.sk = M.SecretKey.fromBytes(sk[0..skl].*) catch {
                al.destroy(h);
                return null;
            };
            return h;
        }
        fn free(h: *KP) callconv(.c) void {
            al.destroy(h);
        }
        fn pkof(h: *const KP, pk: O) callconv(.c) void {
            pk[0..pkl].* = h.pk.toBytes();
        }
        inline fn sg(k: *const M.SecretKey, m: B, ml: usize, c: B, cl: usize, r: *const [32]u8, o: O) c_int {
            var s = k.signerWithContext(r.*, c[0..cl]) catch return 0;
            s.update(m[0..ml]);
            o[0..sgl].* = s.finalize().toBytes();
            return 1;
        }
        fn sign(h: *const KP, m: B, ml: usize, c: B, cl: usize, r: *const [32]u8, o: O) callconv(.c) c_int {
            return sg(&h.sk, m, ml, c, cl, r, o);
        }
        fn sign1(sk: B, l: usize, m: B, ml: usize, c: B, cl: usize, r: *const [32]u8, o: O) callconv(.c) c_int {
            if (l != skl) return 0;
            const k = M.SecretKey.fromBytes(sk[0..skl].*) catch return 0;
            return sg(&k, m, ml, c, cl, r, o);
        }
        fn prepverify(h: *const M.PublicKey, m: B, ml: usize, c: B, cl: usize, s: B, sl: usize) callconv(.c) c_int {
            if (sl != sgl) return 0;
            const x = M.Signature.fromBytes(s[0..sgl].*) catch return 0;
            x.verifyWithContext(m[0..ml], h.*, c[0..cl]) catch return 0;
            return 1;
        }
        fn verify(pk: B, pl: usize, m: B, ml: usize, c: B, cl: usize, s: B, sl: usize) callconv(.c) c_int {
            if (pl != pkl) return 0;
            const k = M.PublicKey.fromBytes(pk[0..pkl].*) catch return 0;
            return prepverify(&k, m, ml, c, cl, s, sl);
        }
        fn prep(pk: B, pl: usize) callconv(.c) ?*M.PublicKey {
            if (pl != pkl) return null;
            const h = new(M.PublicKey);
            h.* = M.PublicKey.fromBytes(pk[0..pkl].*) catch {
                al.destroy(h);
                return null;
            };
            return h;
        }
        fn prepfree(h: *M.PublicKey) callconv(.c) void {
            al.destroy(h);
        }
        comptime {
            for (.{ "keygen", "fromseed", "import", "free", "pkof", "sign", "sign1", "verify", "prep", "prepfree", "prepverify" }) |f| ex(&@field(@This(), f), f ++ n);
        }
    };
}

fn Kem(comptime M: type, comptime n: []const u8) type {
    return struct {
        const ekl = M.PublicKey.encoded_length;
        const dkl = M.SecretKey.encoded_length;
        const ctl = M.ciphertext_length;
        fn keygen(s: *const [64]u8, e: O, d: O) callconv(.c) c_int {
            const k = M.KeyPair.generateDeterministic(s.*) catch return 0;
            d[0..dkl].* = k.secret_key.toBytes();
            e[0..ekl].* = d[dkl - 64 - ekl ..][0..ekl].*; // the encoded secret key holds the encoded public key
            return 1;
        }
        fn ek(p: B, l: usize) callconv(.c) ?*M.PublicKey {
            if (l != ekl) return null;
            const h = new(M.PublicKey);
            h.* = M.PublicKey.fromBytes(p[0..ekl]) catch {
                al.destroy(h);
                return null;
            };
            return h;
        }
        fn ekfree(h: *M.PublicKey) callconv(.c) void {
            al.destroy(h);
        }
        fn enc(h: *const M.PublicKey, m: *const [32]u8, ct: O, ss: O) callconv(.c) c_int {
            const r = h.encapsDeterministic(m);
            ct[0..ctl].* = r.ciphertext;
            ss[0..32].* = r.shared_secret;
            return 1;
        }
        fn enc1(p: B, l: usize, m: *const [32]u8, ct: O, ss: O) callconv(.c) c_int {
            if (l != ekl) return 0;
            const k = M.PublicKey.fromBytes(p[0..ekl]) catch return 0;
            return enc(&k, m, ct, ss);
        }
        fn dk(p: B, l: usize) callconv(.c) ?*M.SecretKey {
            if (l != dkl) return null;
            const h = new(M.SecretKey);
            h.* = M.SecretKey.fromBytes(p[0..dkl]) catch {
                al.destroy(h);
                return null;
            };
            return h;
        }
        fn dkfree(h: *M.SecretKey) callconv(.c) void {
            al.destroy(h);
        }
        fn dec(h: *const M.SecretKey, c: B, l: usize, ss: O) callconv(.c) c_int {
            if (l != ctl) return 0;
            ss[0..32].* = h.decaps(c[0..ctl]) catch return 0;
            return 1;
        }
        fn dec1(p: B, l: usize, c: B, cl: usize, ss: O) callconv(.c) c_int {
            if (l != dkl) return 0;
            const k = M.SecretKey.fromBytes(p[0..dkl]) catch return 0;
            return dec(&k, c, cl, ss);
        }
        fn kgdec(s: *const [64]u8, e: O, c: B, cl: usize, ss: O) callconv(.c) c_int {
            const k = M.KeyPair.generateDeterministic(s.*) catch return 0;
            e[0..ekl].* = k.public_key.toBytes();
            return dec(&k.secret_key, c, cl, ss);
        }
        const prep = ek;
        const pfree = ekfree;
        const penc = enc;
        comptime {
            for (.{ "keygen", "ek", "ekfree", "enc", "enc1", "dk", "dkfree", "dec", "dec1", "kgdec", "prep", "pfree", "penc" }) |f| ex(&@field(@This(), f), "kem_" ++ f ++ n);
        }
    };
}

comptime {
    _ = Dsa(crypto.sign.mldsa.MLDSA44, "44");
    _ = Dsa(crypto.sign.mldsa.MLDSA65, "65");
    _ = Dsa(crypto.sign.mldsa.MLDSA87, "87");
    _ = Kem(crypto.kem.ml_kem.MLKem512, "512");
    _ = Kem(crypto.kem.ml_kem.MLKem768, "768");
    _ = Kem(crypto.kem.ml_kem.MLKem1024, "1024");
}
