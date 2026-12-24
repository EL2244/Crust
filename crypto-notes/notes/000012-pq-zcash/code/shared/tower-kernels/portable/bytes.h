// bytes.h: GF(256) and byte moves without GFNI / VBMI, standard basis (products through GF(16)^2 logs)
alignas(64) static u8 NT_[(768+8192)*32]; static u32 ntp=256,ntr;
#define BC4(p) _mm512_broadcast_i32x4(_mm_load_si128((const K*)(p)))
#define T16(...) _mm512_broadcast_i32x4(_mm_setr_epi8(__VA_ARGS__))
#define SH _mm512_shuffle_epi8
AI V nlo(V a){return _mm512_and_si512(a,_mm512_set1_epi8(15));} AI V nhi(V a){return _mm512_and_si512(_mm512_srli_epi16(a,4),_mm512_set1_epi8(15));}
AI V af(V a,u64 m){return vx(SH(BC4(NT_+m),nlo(a)),SH(BC4(NT_+m+16),nhi(a)));}
AI V lg4(V a){return SH(T16(-32,0,1,4,2,8,5,10,3,14,9,7,6,13,11,12),a);} AI V ad4(V a,V b){V s=_mm512_adds_epu8(a,b); return _mm512_min_epu8(s,_mm512_sub_epi8(s,_mm512_set1_epi8(15)));}
AI V s2t(V a){return vx(SH(T16(@CL@),nlo(a)),SH(T16(@CH@),nhi(a)));}
AI V gm(V a,V b){a=s2t(a); b=s2t(b); V a0=nlo(a),a1=nhi(a),b0=nlo(b),b1=nhi(b); return vx3(SH(T16(@E0@),ad4(lg4(a0),lg4(b0))),SH(T16(@E1@),ad4(lg4(a1),lg4(b1))),SH(T16(@E2@),ad4(lg4(vx(a0,a1)),lg4(vx(b0,b1)))));}
struct TB0{}; AI V gm(V a,TB0){return af(a,32*0x21);}
AI K k8t(K a,u8 t){K m=_mm_set1_epi8(15); return _mm_xor_si128(_mm_shuffle_epi8(*(K*)(NT_+32*t),_mm_and_si128(a,m)),_mm_shuffle_epi8(*(K*)(NT_+32*t+16),_mm_and_si128(_mm_srli_epi16(a,4),m)));}
#define IX(k) _mm256_setr_epi8(I1(k,0),I1(k,4))
#define I0(k,o,i) (i>>k&1?k+o:-128)
#define I1(k,o) I0(k,o,0),I0(k,o,1),I0(k,o,2),I0(k,o,3),I0(k,o,4),I0(k,o,5),I0(k,o,6),I0(k,o,7),I0(k,o,8),I0(k,o,9),I0(k,o,10),I0(k,o,11),I0(k,o,12),I0(k,o,13),I0(k,o,14),I0(k,o,15)
AI void ntab(u8*t,const u8*c){__m256i x=_mm256_set1_epi64x(*(const u64*)c); *(__m256i*)t=_mm256_shuffle_epi8(x,IX(0))^_mm256_shuffle_epi8(x,IX(1))^_mm256_shuffle_epi8(x,IX(2))^_mm256_shuffle_epi8(x,IX(3));}
static int ntk=1; AI u64 mcols(const u8*c){u64 h=32*(ntk?ntp++:768+(ntr++&8191)); ntab(NT_+h,c); return h;} // ntk: kept tables
AI V dsw(V x,u64 m,int s){V t=_mm512_ternarylogic_epi64(x,_mm512_srli_epi64(x,s),_mm512_set1_epi64(m),0x28); return vx3(x,t,_mm512_slli_epi64(t,s));}
AI V t8e(V x){return dsw(dsw(dsw(x,0x00aa00aa00aa00aaULL,7),0x0000cccc0000ccccULL,14),0x00000000f0f0f0f0ULL,28);}
AI V bsw(V a){return SH(a,T16(1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14));}
#ifdef A2
AI V pt8(V x){x=SH(x,T16(0,8,1,9,2,10,3,11,4,12,5,13,6,14,7,15)); Y a=P2(x.a,x.b,0x20),b=P2(x.a,x.b,0x31),i=_mm256_setr_epi32(0,4,1,5,2,6,3,7); return{_mm256_permutevar8x32_epi32(_mm256_unpacklo_epi16(a,b),i),_mm256_permutevar8x32_epi32(_mm256_unpackhi_epi16(a,b),i)};}
template<int q> AI V rq(V a){if(q&1){Y c=P2(a.b,a.a,0x21),d=P2(a.a,a.b,0x21); return q&2?V{d,c}:V{c,d};} return q&2?V{a.b,a.a}:a;}
template<int r> AI V rzc(V a){V x=rq<r/16>(a); if(r%16==0)return x; V y=rq<(r/16+1)&3>(a); return{_mm256_alignr_epi8(x.a,y.a,16-r%16),_mm256_alignr_epi8(x.b,y.b,16-r%16)};}
AI V bze(V a,int z){return _mm512_set1_epi8(((u8*)&a)[z]);}
AI V il(V a,V b,int h){Y x=h?a.b:a.a,y=h?b.b:b.a,l=_mm256_unpacklo_epi8(x,y),g=_mm256_unpackhi_epi8(x,y); return{P2(l,g,0x20),P2(l,g,0x31)};}
AI V de(V a,V b,int h){if(h)a=_mm512_srli_epi16(a,8),b=_mm512_srli_epi16(b,8); else a&=_mm512_set1_epi16(255),b&=_mm512_set1_epi16(255); return{_mm256_permute4x64_epi64(_mm256_packus_epi16(a.a,a.b),0xd8),_mm256_permute4x64_epi64(_mm256_packus_epi16(b.a,b.b),0xd8)};}
AI V qab(V a,V b,int h){Y x=h?a.b:a.a,y=h?b.b:b.a,l=_mm256_unpacklo_epi64(x,y),g=_mm256_unpackhi_epi64(x,y); return{P2(l,g,0x20),P2(l,g,0x31)};}
AI Y ye(Y a,Y b,int h){return _mm256_permute4x64_epi64((Y)(h?_mm256_shuffle_ps((__m256)a,(__m256)b,0xdd):_mm256_shuffle_ps((__m256)a,(__m256)b,0x88)),0xd8);} AI V de4(V a,V b,int h){return{ye(a.a,a.b,h),ye(b.a,b.b,h)};}
AI V t44(V x){Y i=_mm256_setr_epi32(0,4,1,5,2,6,3,7),a=_mm256_permutevar8x32_epi32(x.a,i),b=_mm256_permutevar8x32_epi32(x.b,i),l=_mm256_unpacklo_epi64(a,b),g=_mm256_unpackhi_epi64(a,b); return{P2(l,g,0x20),P2(l,g,0x31)};}
#else
AI V pt8(V a){return _mm512_permutexvar_epi16(_mm512_set_epi16(31,23,15,7,30,22,14,6,29,21,13,5,28,20,12,4,27,19,11,3,26,18,10,2,25,17,9,1,24,16,8,0),SH(a,T16(0,8,1,9,2,10,3,11,4,12,5,13,6,14,7,15)));}
template<int r> AI V rzc(V a){if(r%4==0)return _mm512_alignr_epi32(a,a,(16-r/4)&15); return _mm512_alignr_epi8(r<16?a:_mm512_alignr_epi64(a,a,(8-r/16*2)&7),r>48?a:_mm512_alignr_epi64(a,a,(6-r/16*2)&7),16-r%16);}
AI V bze(V a,int z){return SH(_mm512_permutexvar_epi32(_mm512_set1_epi32(z>>2),a),_mm512_set1_epi8(z&3));}
AI V il(V a,V b,int h){return _mm512_permutex2var_epi64(_mm512_unpacklo_epi8(a,b),h?_mm512_setr_epi64(4,5,12,13,6,7,14,15):_mm512_setr_epi64(0,1,8,9,2,3,10,11),_mm512_unpackhi_epi8(a,b));}
AI V de(V a,V b,int h){if(h)a=_mm512_srli_epi16(a,8),b=_mm512_srli_epi16(b,8); else a&=_mm512_set1_epi16(255),b&=_mm512_set1_epi16(255); return _mm512_permutexvar_epi64(_mm512_setr_epi64(0,2,4,6,1,3,5,7),_mm512_packus_epi16(a,b));}
AI V qab(V a,V b,int h){return _mm512_permutex2var_epi64(a,h?_mm512_setr_epi64(4,12,5,13,6,14,7,15):_mm512_setr_epi64(0,8,1,9,2,10,3,11),b);}
AI V de4(V a,V b,int h){return _mm512_permutex2var_epi32(a,_mm512_add_epi32(_mm512_setr_epi32(0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30),_mm512_set1_epi32(h)),b);}
AI V t44(V x){return _mm512_permutexvar_epi32(_mm512_setr_epi32(0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15),x);}
#endif
#define T4B T16(0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15)
AI V ppa(V a){return SH(t44(a),T4B);} AI V ppb(V a){return t44(SH(a,T4B));}
template<int r=63> AI V rze(V a,int n){if constexpr(r==0)return a; else return n==r?rzc<r>(a):rze<r-1>(a,n);}
